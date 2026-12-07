import select
import socket
import ssl
import sys


def relay(tls, local):
    while True:
        ready = [tls] if tls.pending() else select.select([tls, local], [], [], 5)[0]
        if local in ready:
            data = local.recv(65536)
            if not data:
                tls.settimeout(0.2)
                tls.unwrap().close()
                return
            tls.sendall(data)
        if tls in ready:
            data = tls.recv(65536)
            if not data:
                return
            local.sendall(data)
        if not ready:
            return


context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
context.minimum_version = ssl.TLSVersion.TLSv1_2
context.load_cert_chain(sys.argv[1], sys.argv[2])
with socket.socket(fileno=0) as network, socket.socket(fileno=1) as local:
    network.settimeout(5)
    local.settimeout(5)
    try:
        with context.wrap_socket(network, server_side=True) as tls:
            relay(tls, local)
    except OSError:
        pass
