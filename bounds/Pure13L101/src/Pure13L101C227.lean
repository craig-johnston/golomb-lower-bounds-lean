import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step441 : Forces 13 101 5 [1,0,0,2,0,3,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca649cc4472905962882),(1,p 0xcb2cb29a641cc3c62904922082),(1,p 0xcb2ca69a239cc34529038e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step442 : Forces 13 101 5 [1,4,0,2,0,3,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414834618830c2),(52,p 0x65965965524e622414834518820c2),(769,p 0x65965955320e61e394824418820c2),(154,p 0x65965955120e61a314824418820c2),(154,p 0x6596534d120e61a314824418820c2),(307,p 0x64c5ac4210),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step443 : Forces 13 101 5 [1,0,4,2,0,3,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414818a31a3082),(52,p 0x65965965524e622414818a3162082),(769,p 0x32cb2caa990730f1ca4122082),(154,p 0x32cb2caa890730d18a4122082),(154,p 0x32cb29a6890730d18a4122082),(307,p 0x3262d621080a1082),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step444 : Forces 13 101 5 [1,0,0,2,4,3,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e610728839069a3082),(52,p 0x65965965524e61072883906962082),(769,p 0x65965955320e60e72873904922082),(154,p 0x196596554483984922082),(154,p 0x196594d34483984922082),(307,p 0x3262d621080a1082),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step445 : Forces 13 101 5 [1,0,0,2,0,3,4,0,0,0,0,0] [] Required := by
  refine priced 10002 [(376,p 0x65965964b41c4a0c4482906962882),(93,p 0x65965964b41c4a0c4482905962882),(329,p 0x6596594c941c420c3c72905922082),(376,p 0x6596594c941c420c3c62904922082),(141,p 0x32cb29a2420e2c52904922082),(93,p 0xcb25a9421080a1082),(282,p 0x192d6b0a1082),(423,p 0x64b5ac1084)] ?_
  decide +kernel

theorem step446 : Forces 13 101 5 [1,0,0,2,0,3,0,4,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965931282a49cc44829069a3082),(52,p 0x65965931282a49cc4482906962082),(769,p 0x65965929282641cc3c72904922082),(154,p 0x65965929282241cc3462904922082),(154,p 0x65965325282241cc3462904922082),(307,p 0x19316b0a1082),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step447 : Forces 13 101 5 [1,0,0,2,0,3,0,0,4,0,0,0] [] Required := by
  refine priced 10002 [(238,p 0x65964c524caa51cc4c729069a3082),(119,p 0x65964c524ca649cc4c729069a3082),(595,p 0x65964c524aa649cc3c62904922082),(238,p 0x65964c5249a641cc3c62904922082),(120,p 0x65964c52499e39cc3c629038e1882),(119,p 0xc98b58629438a1082),(238,p 0x64c5ac38a1082),(119,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step448 : Forces 13 101 5 [1,0,0,2,0,3,0,0,0,4,0,0] [] Required := by
  refine priced 10000 [(456,p 0x659316a32cae41cc4482906962882),(83,p 0x659316a32ba641cc3c72905922082),(125,p 0x659316a32aa641cc3c72905922082),(83,p 0x659316a32aa641cc3c62904922082),(124,p 0x659316a329a641cc3c62904922082),(208,p 0x659316a329a241cc3c62904922082),(83,p 0x659316a329a241cc3462904922082),(166,p 0x659316a2e9a241cc3462904922082),(249,p 0x32c96b5111ce70a1082),(622,p 0xc6301084)] ?_
  decide +kernel

theorem step449 : Forces 13 101 5 [1,0,0,2,0,3,0,0,0,0,4,0] [] Required := by
  refine priced 10003 [(256,p 0x64c62ccb2caa49cc44829069a3082),(52,p 0x64c62ccb2caa49cc4482906962082),(769,p 0x64c62ccb2aa641cc3c72904922082),(154,p 0x64c62ccb2aa241cc3462904922082),(154,p 0x64c62cca69a241cc3462904922082),(307,p 0x32631621080a1082),(770,p 0x6318)] ?_
  decide +kernel

theorem step1621 : Forces 13 101 6 [1,0,0,2,0,3,0,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc4472905962882),(1,p 0x32cb29a641cc3c62904922082),(1,p 0x32ca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step1622 : Forces 13 101 6 [1,5,0,2,0,3,0,0,0,0,0,4] [] Required := by
  refine priced 10004 [(455,p 0x1965965528e622414834618830c2),(303,p 0x1965955324e61e394824418820c2),(151,p 0x1965955120e61a314824418820c2),(303,p 0x196574d120e61a314824418820c2),(303,p 0x5ca52839ce),(1818,p 0x5ad6)] ?_
  decide +kernel

theorem step1623 : Forces 13 101 6 [1,0,5,2,0,3,0,0,0,0,0,4] [] Required := by
  refine priced 10001 [(179,p 0x1965965524e62241481ca3162882),(90,p 0x1965955320e61e39481ca3162882),(18,p 0x1965955320e61e314818a3122082),(788,p 0x1965955320e61a314818a3122082),(90,p 0x196594d320e61a314818a3122082),(18,p 0x196554d320e61a314818a3122082),(376,p 0x196534d320e616294814a3122082),(18,p 0x1965345120e616294814a3122082),(143,p 0x64a52839ce),(359,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step1624 : Forces 13 101 6 [1,0,0,2,5,3,0,0,0,0,0,4] [] Required := by
  refine priced 9999 [(329,p 0x1965965520e61072883906962882),(66,p 0x1965965320e61072883905962882),(263,p 0x1965965320e61072873905962882),(66,p 0x1965955320e61072873905962882),(197,p 0x1965955320e60e72873905962882),(197,p 0x196594d320e60e72873905922082),(724,p 0x6554d11ce70a1082)] ?_
  decide +kernel

theorem step1625 : Forces 13 101 6 [1,0,0,2,0,3,5,0,0,0,0,4] [] Required := by
  refine priced 10006 [(45,p 0x1965964c41c620c5492908a24082),(123,p 0x1965964c41c620c4c92908a24082),(45,p 0x1965964c41c620c4c929079e3882),(37,p 0x1965954941c4a0c44829079a3082),(971,p 0x196594c941c420c3c62904922082),(217,p 0x325a9421080a1082),(241,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step1626 : Forces 13 101 6 [1,0,0,2,0,3,0,5,0,0,0,4] [] Required := by
  refine priced 9998 [(408,p 0x1965931282e49cc4482906962882),(204,p 0x1965931282a49cc4482906962882),(204,p 0x196592d282641cc3462905922082),(408,p 0x1965525282241cc3462904922082),(205,p 0x3252941ce70a1082),(1020,p 0xb5ac1084)] ?_
  decide +kernel

theorem step1627 : Forces 13 101 6 [1,0,0,2,0,3,0,0,5,0,0,4] [] Required := by
  refine priced 10000 [(303,p 0x1964c524caa49cc3c72906962882),(152,p 0x1964c524ca649cc3c72905962882),(151,p 0x1964c524ba649cc3c72905962882),(152,p 0x1964c524ba649cc3c72905922082),(454,p 0x1964c524aa649cc3c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1628 : Forces 13 101 6 [1,0,0,2,0,3,0,0,0,5,0,4] [] Required := by
  refine priced 10002 [(152,p 0x19316a32cb259cc44829079a3082),(151,p 0x19316a32cae51cc44829069a3082),(253,p 0x19316a32ba241cc3c72904922082),(353,p 0x19316a32aa241cc3c72904922082),(253,p 0x19316a32aa241cc3c62904922082),(176,p 0x19316a2a8a241cc3462904922082),(379,p 0x5ad621080a1082)] ?_
  decide +kernel

theorem step4606 : Forces 13 101 7 [1,0,0,2,0,3,0,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step25141 : Forces 13 101 9 [1,6,0,2,0,3,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25142 : Forces 13 101 9 [1,6,8,2,0,3,0,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step25143 : Forces 13 101 9 [1,6,0,2,8,3,0,0,0,0,5,4] [] Required := by
  refine priced 10002 [(667,p 0x32cb2a92730839441c834618830c2),(333,p 0x32caa890730739439c824418820c2),(333,p 0xba689e39cc),(334,p 0x2a4a52)] ?_
  decide +kernel

theorem step25144 : Forces 13 101 9 [1,6,0,2,0,3,8,0,0,0,5,4] [] Required := by
  refine priced 10003 [(556,p 0x32caa4a0e25061e394824418820c2),(1111,p 0x32ba64a0e21061e394824418820c2),(555,p 0xa5284210)] ?_
  decide +kernel

theorem step107453 : Forces 13 101 11 [1,6,0,2,0,3,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107454 : Forces 13 101 11 [1,6,10,2,0,3,0,8,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step107455 : Forces 13 101 11 [1,6,0,2,10,3,0,8,0,0,5,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(834,p 0x5c94a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step173691 : Forces 13 101 12 [1,6,0,2,0,3,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173692 : Forces 13 101 12 [1,6,11,2,0,3,10,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step173693 : Forces 13 101 12 [1,6,0,2,11,3,10,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step173694 : Forces 13 101 12 [1,6,0,2,0,3,10,8,11,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step261968 : Forces 13 101 13 [1,6,0,2,0,3,10,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261969 : Forces 13 101 13 [1,6,12,2,0,3,10,8,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step261970 : Forces 13 101 13 [1,6,0,2,12,3,10,8,0,11,5,4] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step261971 : Forces 13 101 13 [1,6,0,2,0,3,10,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step173695 : Forces 13 101 12 [1,6,0,2,0,3,10,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step261968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261969⟩, True.intro⟩, step261970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107456 : Forces 13 101 11 [1,6,0,2,0,3,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step173691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173692⟩, True.intro⟩, step173693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173694⟩, step173695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107457 : Forces 13 101 11 [1,6,0,2,0,3,0,8,10,0,5,4] [] Required := by
  refine priced 10001 [(179,p 0x19314918a41524e622414834618830c2),(357,p 0x19314918a41324e61e394834418820c2),(178,p 0x19314914a41324e61e394834418820c2),(357,p 0x19314914a41324e61e39482c418820c2),(179,p 0x19314914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step173696 : Forces 13 101 12 [1,6,0,2,0,3,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173697 : Forces 13 101 12 [1,6,11,2,0,3,0,8,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step173698 : Forces 13 101 12 [1,6,0,2,11,3,0,8,0,10,5,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step173699 : Forces 13 101 12 [1,6,0,2,0,3,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173700 : Forces 13 101 12 [1,6,0,2,0,3,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step107458 : Forces 13 101 11 [1,6,0,2,0,3,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step173696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173697⟩, True.intro⟩, step173698⟩, True.intro⟩, step173699⟩, True.intro⟩, step173700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55680 : Forces 13 101 10 [1,6,0,2,0,3,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step107453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107454⟩, True.intro⟩, step107455⟩, True.intro⟩, step107456⟩, True.intro⟩, step107457⟩, step107458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25145 : Forces 13 101 9 [1,6,0,2,0,3,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55680
  decide +kernel

theorem step25146 : Forces 13 101 9 [1,6,0,2,0,3,0,0,8,0,5,4] [] Required := by
  refine priced 9998 [(156,p 0x32629265528e622414834618830c2),(156,p 0x32629265324e61e394834618830c2),(625,p 0x3262925d324e61e39482c418820c2),(313,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step25147 : Forces 13 101 9 [1,6,0,2,0,3,0,0,0,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step11371 : Forces 13 101 8 [1,6,0,2,0,3,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step25141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25142⟩, True.intro⟩, step25143⟩, True.intro⟩, step25144⟩, step25145⟩, step25146⟩, step25147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4607 : Forces 13 101 7 [1,6,0,2,0,3,0,0,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step11371
  decide +kernel

theorem step4608 : Forces 13 101 7 [1,0,6,2,0,3,0,0,0,0,5,4] [] Required := by
  refine priced 10002 [(1111,p 0x65955320e61e314818a3122082),(556,p 0x6554d120e61a294814a3122082),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step4609 : Forces 13 101 7 [1,0,0,2,6,3,0,0,0,0,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step4610 : Forces 13 101 7 [1,0,0,2,0,3,6,0,0,0,5,4] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step4611 : Forces 13 101 7 [1,0,0,2,0,3,0,6,0,0,5,4] [] Required := by
  refine priced 10001 [(333,p 0x65931282a49cc4482906962882),(334,p 0x65931282a49cc4482906922082),(333,p 0x65729282241cc3462904922082),(333,p 0x65525282241cc3462904922082)] ?_
  decide +kernel

theorem step4612 : Forces 13 101 7 [1,0,0,2,0,3,0,0,6,0,5,4] [] Required := by
  refine priced 5002 [(76,p 0x64c524cb261cc4c929069a3082),(227,p 0x64c524ca649cc3c72906962882),(303,p 0x64c5249a641cc3c62904922082)] ?_
  decide +kernel

theorem step4613 : Forces 13 101 7 [1,0,0,2,0,3,0,0,0,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x32aa241cc3c72904922082)] ?_
  decide +kernel

theorem step1629 : Forces 13 101 6 [1,0,0,2,0,3,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step4606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4607⟩, step4608⟩, True.intro⟩, step4609⟩, True.intro⟩, step4610⟩, step4611⟩, step4612⟩, step4613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450 : Forces 13 101 5 [1,0,0,2,0,3,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step1621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1622⟩, step1623⟩, True.intro⟩, step1624⟩, True.intro⟩, step1625⟩, step1626⟩, step1627⟩, step1628⟩, step1629⟩, True.intro⟩
  decide +kernel

theorem step96 : Forces 13 101 4 [1,0,0,2,0,3,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step442⟩, step443⟩, True.intro⟩, step444⟩, True.intro⟩, step445⟩, step446⟩, step447⟩, step448⟩, step449⟩, step450⟩
  decide +kernel

theorem step451 : Forces 13 101 5 [1,0,0,2,0,0,3,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb2c9283934472905962882),(1,p 0xcb2cb299283913c62904922082),(1,p 0xcb2ca6990838f34529038e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step452 : Forces 13 101 5 [1,4,0,2,0,0,3,0,0,0,0,0] [] Required := by
  refine priced 10002 [(376,p 0x65965964b41c9a2414834518828c2),(93,p 0x65965964b41c9a241482c518828c2),(329,p 0x6596594c941c89e39482c418820c2),(376,p 0x6596594c941c89e314824418820c2),(141,p 0x65965344841c796294824418820c2),(93,p 0x32c96a508420318c),(705,p 0x325ad6)] ?_
  decide +kernel

theorem step453 : Forces 13 101 5 [1,0,4,2,0,0,3,0,0,0,0,0] [] Required := by
  refine priced 10001 [(376,p 0x65965964b41c9a2414818a3162882),(93,p 0x65965964b41c9a2414814a3162882),(329,p 0x6596594c941c89e394814a3122082),(376,p 0x32cb2ca64a0e44f18a4122082),(141,p 0x32cb29a2420e3cb14a4122082),(93,p 0x1964b528421018c60a1082),(282,p 0x192d6b0a1082),(423,p 0x64b5ac1084)] ?_
  decide +kernel

theorem step454 : Forces 13 101 5 [1,0,0,2,4,0,3,0,0,0,0,0] [] Required := by
  refine priced 9998 [(256,p 0x65965964b41c99262873106962882),(257,p 0x6596595ca41c89062873105962882),(256,p 0x65965954941c89062873105962882),(257,p 0x32cb2aa64a0e3c731458e1882),(512,p 0x32cb2aa6420e3c731438e1882),(770,p 0x64b5ac1084),(513,p 0x325ad6)] ?_
  decide +kernel

theorem step455 : Forces 13 101 5 [1,0,0,2,0,4,3,0,0,0,0,0] [] Required := by
  refine priced 10002 [(376,p 0x65965964b41c4a0c4482906962882),(93,p 0x65965964b41c4a0c4482905962882),(329,p 0x6596594c941c420c3c72905922082),(376,p 0x6596594c941c420c3c62904922082),(141,p 0x32cb29a2420e2c52904922082),(93,p 0xcb25a9421080a1082),(282,p 0x192d6b0a1082),(423,p 0x64b5ac1084)] ?_
  decide +kernel

theorem step456 : Forces 13 101 5 [1,0,0,2,0,0,3,4,0,0,0,0] [] Required := by
  refine priced 10002 [(376,p 0x65965931281693934482906962882),(93,p 0x65965931281693934482905962882),(329,p 0x65965925281293913c72905922082),(376,p 0x65965925281293913c62904922082),(141,p 0xcb2c92948f2c52904922082),(93,p 0xcb25a9418c60a1082),(282,p 0x192d6b0a1082),(423,p 0x64b5ac1084)] ?_
  decide +kernel

theorem step457 : Forces 13 101 5 [1,0,0,2,0,0,3,0,4,0,0,0] [] Required := by
  refine priced 10002 [(376,p 0x65964c524c9683934482906962882),(93,p 0x65964c524c9683934482905962882),(329,p 0x65964c52499283913c72905922082),(376,p 0x65964c52499283913c62904922082),(141,p 0x1964c528890838f2c52904922082),(93,p 0x1964b528421018c60a1082),(282,p 0x192d6b0a1082),(423,p 0x64b5ac1084)] ?_
  decide +kernel

theorem step458 : Forces 13 101 5 [1,0,0,2,0,0,3,0,0,4,0,0] [] Required := by
  refine priced 10000 [(456,p 0x659316a32c9683914482906962882),(83,p 0x659316a32b9283913c72905922082),(125,p 0x659316a32a9283913c72905922082),(83,p 0x659316a32a9283913c62904922082),(124,p 0x659316a3299283913c62904922082),(208,p 0x659316a3299083913c62904922082),(83,p 0x659316a3299083913462904922082),(166,p 0x659316a2e99083913462904922082),(249,p 0x1964b5a8421018c60a1082),(622,p 0xc6301084)] ?_
  decide +kernel

theorem step459 : Forces 13 101 5 [1,0,0,2,0,0,3,0,0,0,4,0] [] Required := by
  refine priced 10004 [(330,p 0x64c62ccb2c9683934482906962882),(769,p 0x64c62ccb2a9283913c72905922082),(55,p 0x64c62ccae99283913c72904922082),(55,p 0x64c62ccaa99283912c52904922082),(55,p 0x64c62ccaa89083912c52904922082),(55,p 0x64c62cca689083912c52904922082),(110,p 0x326316294a22420e18c60a1082),(604,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1630 : Forces 13 101 6 [1,0,0,2,0,0,3,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c9283934472905962882),(1,p 0x32cb299283913c62904922082),(1,p 0x32ca6990838f34529038e1882)] ?_
  decide +kernel

theorem step11372 : Forces 13 101 8 [1,5,0,2,0,0,3,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step11373 : Forces 13 101 8 [1,5,7,2,0,0,3,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step11374 : Forces 13 101 8 [1,5,0,2,7,0,3,0,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step11375 : Forces 13 101 8 [1,5,0,2,0,7,3,0,0,0,0,4] [] Required := by
  refine priced 10002 [(588,p 0xcb2caa520e25062239482c418820c2),(392,p 0xcb2ca64a0e21061e394824418820c2),(196,p 0xcb2ca64a0e21061e314824418820c2),(393,p 0xcb2aa6420e21061e314824418820c2),(98,p 0x19294a22420e),(98,p 0x2e5294)] ?_
  decide +kernel

theorem step11376 : Forces 13 101 8 [1,5,0,2,0,0,3,7,0,0,0,4] [] Required := by
  refine priced 10002 [(90,p 0xcb2c98940c49c9a2414844718838c2),(586,p 0xcb2c98940b49c9a2414834518828c2),(450,p 0xcb2a92940949c89a294824418820c2),(225,p 0x64a528318c),(451,p 0x2e5294)] ?_
  decide +kernel

theorem step11377 : Forces 13 101 8 [1,5,0,2,0,0,3,0,7,0,0,4] [] Required := by
  refine priced 16 [(1,p 0xcb262925ca41c99e39482c518828c2),(1,p 0xcb2629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step11378 : Forces 13 101 8 [1,5,0,2,0,0,3,0,0,7,0,4] [] Required := by
  refine priced 10003 [(714,p 0xc98b51954a41c89e39482c418820c2),(715,p 0xc98b51754941c89e39482c418820c2),(714,p 0xb5ac4210)] ?_
  decide +kernel

theorem step25148 : Forces 13 101 9 [1,5,0,2,0,0,3,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25149 : Forces 13 101 9 [1,5,8,2,0,0,3,0,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step25150 : Forces 13 101 9 [1,5,0,2,8,0,3,0,0,0,7,4] [] Required := by
  refine priced 10000 [(926,p 0x32cae520e44831441882c518828c2),(185,p 0x32ca6420e44731439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step25151 : Forces 13 101 9 [1,5,0,2,0,8,3,0,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step25152 : Forces 13 101 9 [1,5,0,2,0,0,3,8,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step25153 : Forces 13 101 9 [1,5,0,2,0,0,3,0,8,0,7,4] [] Required := by
  refine priced 10001 [(187,p 0x32629264a41c9a239482c518828c2),(250,p 0x32629254a41c99e39482c518828c2),(390,p 0x32629254a41c99e39482c418820c2),(218,p 0x32629254941c99e39482c418820c2),(47,p 0x32629254941c89e39482c418820c2),(140,p 0x32629254941c79e39482c418820c2),(32,p 0x3252924c941c79e39482c418820c2),(46,p 0x52944c941c796294824418820c2)] ?_
  decide +kernel

theorem step55681 : Forces 13 101 10 [1,5,0,2,0,0,3,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step55682 : Forces 13 101 10 [1,5,9,2,0,0,3,0,0,8,7,4] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55683 : Forces 13 101 10 [1,5,0,2,9,0,3,0,0,8,7,4] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55684 : Forces 13 101 10 [1,5,0,2,0,9,3,0,0,8,7,4] [] Required := by
  refine priced 7 [(1,p 0xcaa4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step107459 : Forces 13 101 11 [1,5,0,2,0,0,3,9,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107460 : Forces 13 101 11 [1,5,10,2,0,0,3,9,0,8,7,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step107461 : Forces 13 101 11 [1,5,0,2,10,0,3,9,0,8,7,4] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step107462 : Forces 13 101 11 [1,5,0,2,0,10,3,9,0,8,7,4] [] Required := by
  refine priced 10003 [(556,p 0x32525029271e394824418820c2),(1111,p 0x2e4a5025271e394824418820c2)] ?_
  decide +kernel

theorem step107463 : Forces 13 101 11 [1,5,0,2,0,0,3,9,10,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step55685 : Forces 13 101 10 [1,5,0,2,0,0,3,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step107459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107460⟩, True.intro⟩, step107461⟩, step107462⟩, True.intro⟩, True.intro⟩, step107463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55686 : Forces 13 101 10 [1,5,0,2,0,0,3,0,9,8,7,4] [] Required := by
  refine priced 7 [(1,p 0x54941c89e39482c418820c2)] ?_
  decide +kernel

theorem step25154 : Forces 13 101 9 [1,5,0,2,0,0,3,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step55681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55682⟩, True.intro⟩, step55683⟩, step55684⟩, True.intro⟩, step55685⟩, step55686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11379 : Forces 13 101 8 [1,5,0,2,0,0,3,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step25148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25149⟩, True.intro⟩, step25150⟩, step25151⟩, True.intro⟩, step25152⟩, step25153⟩, step25154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4614 : Forces 13 101 7 [1,5,0,2,0,0,3,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step11372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11373⟩, True.intro⟩, step11374⟩, step11375⟩, True.intro⟩, step11376⟩, step11377⟩, step11378⟩, step11379⟩, True.intro⟩
  decide +kernel

theorem step1631 : Forces 13 101 6 [1,5,0,2,0,0,3,0,0,0,0,4] [] Required := by
  refine advance 0 2 ?_ step4614
  decide +kernel

theorem step1632 : Forces 13 101 6 [1,0,5,2,0,0,3,0,0,0,0,4] [] Required := by
  refine priced 10001 [(179,p 0x1965964a41c9a241481ca3162882),(90,p 0x1965954941c89e39481ca3162882),(18,p 0x1965954941c89e314818a3122082),(788,p 0x1965954941c89a314818a3122082),(90,p 0x196594c941c89a314818a3122082),(18,p 0x196554c941c89a314818a3122082),(376,p 0x196534c941c896294814a3122082),(18,p 0x1965344841c896294814a3122082),(143,p 0x64a528318c),(215,p 0xc5ac318c),(144,p 0x62d6)] ?_
  decide +kernel

theorem step1633 : Forces 13 101 6 [1,0,0,2,5,0,3,0,0,0,0,4] [] Required := by
  refine priced 9999 [(329,p 0x1965964a41c89062883106962882),(66,p 0x1965964941c89062883105962882),(263,p 0x1965964941c89062873105962882),(66,p 0x1965954941c89062873105962882),(197,p 0x1965954941c88e62873105962882),(197,p 0x196594c941c88e62873105922082),(724,p 0x32aa6421018c60a1082)] ?_
  decide +kernel

theorem step1634 : Forces 13 101 6 [1,0,0,2,0,5,3,0,0,0,0,4] [] Required := by
  refine priced 10006 [(45,p 0x1965964c41c620c5492908a24082),(123,p 0x1965964c41c620c4c92908a24082),(45,p 0x1965964c41c620c4c929079e3882),(37,p 0x1965954941c4a0c44829079a3082),(971,p 0x196594c941c420c3c62904922082),(217,p 0x325a9421080a1082),(241,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step1635 : Forces 13 101 6 [1,0,0,2,0,0,3,5,0,0,0,4] [] Required := by
  refine priced 9998 [(408,p 0x1965931281693934482906962882),(204,p 0x1965931281493934482906962882),(204,p 0x196592d281293913462905922082),(408,p 0xcb2a9294113462904922082),(205,p 0x32529418c60a1082),(1020,p 0xb5ac1084)] ?_
  decide +kernel

theorem step1636 : Forces 13 101 6 [1,0,0,2,0,0,3,0,5,0,0,4] [] Required := by
  refine priced 10000 [(303,p 0x1964c524c9483933c72906962882),(152,p 0x1964c524c9283933c72905962882),(151,p 0x1964c524b9283933c72905962882),(152,p 0x1964c524b9283933c72905922082),(454,p 0x1964c524a9283933c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1637 : Forces 13 101 6 [1,0,0,2,0,0,3,0,0,5,0,4] [] Required := by
  refine priced 16 [(2,p 0x19316a32a9483913c72905922082),(1,p 0x64c5a8890838f2c529048a1082)] ?_
  decide +kernel

theorem step4615 : Forces 13 101 7 [1,0,0,2,0,0,3,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step25155 : Forces 13 101 9 [1,6,0,2,0,0,3,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25156 : Forces 13 101 9 [1,6,8,2,0,0,3,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step25157 : Forces 13 101 9 [1,6,0,2,8,0,3,0,0,0,5,4] [] Required := by
  refine priced 10000 [(926,p 0x32cae520e44831441882c518828c2),(185,p 0x32ca6420e44731439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step25158 : Forces 13 101 9 [1,6,0,2,0,8,3,0,0,0,5,4] [] Required := by
  refine priced 10003 [(556,p 0x32caa4a0e25061e394824418820c2),(1111,p 0x32ba64a0e21061e394824418820c2),(555,p 0xa5284210)] ?_
  decide +kernel

theorem step107464 : Forces 13 101 11 [1,6,0,2,0,0,3,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107465 : Forces 13 101 11 [1,6,10,2,0,0,3,8,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step107466 : Forces 13 101 11 [1,6,0,2,10,0,3,8,0,0,5,4] [] Required := by
  refine priced 4999 [(345,p 0x1964b4a0524e4c8314418834518828c2),(172,p 0x1964b4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step107467 : Forces 13 101 11 [1,6,0,2,0,10,3,8,0,0,5,4] [] Required := by
  refine priced 10001 [(625,p 0x1964c4a05a4e252622414834518828c2),(417,p 0xcaa4a5025271e314824418820c2),(208,p 0xcaa4a50252716294824418820c2),(625,p 0x5294)] ?_
  decide +kernel

theorem step107468 : Forces 13 101 11 [1,6,0,2,0,0,3,8,10,0,5,4] [] Required := by
  refine priced 10001 [(471,p 0x19314918a40b51c9a2414834518828c2),(117,p 0xc98a48b52089e39482c518820c2),(118,p 0x64c52489e39482c418820c2),(235,p 0x64c52489e314824418820c2),(353,p 0x64b52489a314824418820c2)] ?_
  decide +kernel

theorem step261972 : Forces 13 101 13 [1,6,0,2,0,0,3,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step261973 : Forces 13 101 13 [1,6,12,2,0,0,3,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step261974 : Forces 13 101 13 [1,6,0,2,12,0,3,8,0,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step261975 : Forces 13 101 13 [1,6,0,2,0,12,3,8,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step261976 : Forces 13 101 13 [1,6,0,2,0,0,3,8,12,10,5,4] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step173701 : Forces 13 101 12 [1,6,0,2,0,0,3,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step261972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261973⟩, True.intro⟩, step261974⟩, step261975⟩, True.intro⟩, True.intro⟩, step261976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107469 : Forces 13 101 11 [1,6,0,2,0,0,3,8,0,10,5,4] [] Required := by
  refine advance 6 8 ?_ step173701
  decide +kernel

theorem step55687 : Forces 13 101 10 [1,6,0,2,0,0,3,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step107464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107465⟩, True.intro⟩, step107466⟩, step107467⟩, True.intro⟩, True.intro⟩, step107468⟩, step107469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25159 : Forces 13 101 9 [1,6,0,2,0,0,3,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55687
  decide +kernel

theorem step25160 : Forces 13 101 9 [1,6,0,2,0,0,3,0,8,0,5,4] [] Required := by
  refine priced 10001 [(187,p 0x32629264a41c9a239482c518828c2),(250,p 0x32629254a41c99e39482c518828c2),(390,p 0x32629254a41c99e39482c418820c2),(218,p 0x32629254941c99e39482c418820c2),(47,p 0x32629254941c89e39482c418820c2),(140,p 0x32629254941c79e39482c418820c2),(32,p 0x3252924c941c79e39482c418820c2),(46,p 0x52944c941c796294824418820c2)] ?_
  decide +kernel

theorem step107470 : Forces 13 101 11 [1,6,0,2,0,0,3,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step107471 : Forces 13 101 11 [1,6,10,2,0,0,3,0,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step107472 : Forces 13 101 11 [1,6,0,2,10,0,3,0,0,8,5,4] [] Required := by
  refine priced 9997 [(339,p 0xcb25a0e4c831441883c518828c2),(169,p 0xcb25a0e44731439882c518828c2),(678,p 0xca64a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step107473 : Forces 13 101 11 [1,6,0,2,0,10,3,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step107474 : Forces 13 101 11 [1,6,0,2,0,0,3,10,0,8,5,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step107475 : Forces 13 101 11 [1,6,0,2,0,0,3,0,10,8,5,4] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step55688 : Forces 13 101 10 [1,6,0,2,0,0,3,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step107470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107471⟩, True.intro⟩, step107472⟩, step107473⟩, True.intro⟩, step107474⟩, step107475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25161 : Forces 13 101 9 [1,6,0,2,0,0,3,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step55688
  decide +kernel

theorem step11380 : Forces 13 101 8 [1,6,0,2,0,0,3,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step25155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25156⟩, True.intro⟩, step25157⟩, step25158⟩, True.intro⟩, step25159⟩, step25160⟩, step25161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4616 : Forces 13 101 7 [1,6,0,2,0,0,3,0,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step11380
  decide +kernel

theorem step4617 : Forces 13 101 7 [1,0,6,2,0,0,3,0,0,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x6594c941c89e314814a3122082)] ?_
  decide +kernel

theorem step4618 : Forces 13 101 7 [1,0,0,2,6,0,3,0,0,0,5,4] [] Required := by
  refine priced 9998 [(238,p 0x65964c41ca92628931079e3882),(476,p 0x6595ca41c89062873105962882),(238,p 0x65954a41c88e62873105962882),(715,p 0x294a0a1082)] ?_
  decide +kernel

theorem step4619 : Forces 13 101 7 [1,0,0,2,0,6,3,0,0,0,5,4] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step4620 : Forces 13 101 7 [1,0,0,2,0,0,3,6,0,0,5,4] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step4621 : Forces 13 101 7 [1,0,0,2,0,0,3,0,6,0,5,4] [] Required := by
  refine priced 16 [(1,p 0x64c524b9483933c72905962882),(1,p 0x64c524a9283933c72905922082)] ?_
  decide +kernel

theorem step4622 : Forces 13 101 7 [1,0,0,2,0,0,3,0,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x32a9483913c72905922082),(1,p 0x26890838f2c529048a1082)] ?_
  decide +kernel

theorem step1638 : Forces 13 101 6 [1,0,0,2,0,0,3,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step4615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4616⟩, step4617⟩, True.intro⟩, step4618⟩, step4619⟩, True.intro⟩, step4620⟩, step4621⟩, step4622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step460 : Forces 13 101 5 [1,0,0,2,0,0,3,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step1630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1631⟩, step1632⟩, True.intro⟩, step1633⟩, step1634⟩, True.intro⟩, step1635⟩, step1636⟩, step1637⟩, step1638⟩, True.intro⟩
  decide +kernel

theorem step97 : Forces 13 101 4 [1,0,0,2,0,0,3,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step452⟩, step453⟩, True.intro⟩, step454⟩, step455⟩, True.intro⟩, step456⟩, step457⟩, step458⟩, step459⟩, step460⟩
  decide +kernel

theorem step98 : Forces 13 101 4 [1,0,0,2,0,0,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(615,p 0xcb2cb262505d34482906962882),(154,p 0xcb2cb25a504d13462905922082),(462,p 0xcb2caa4a504513462904922082),(154,p 0xcb2529418c60a1082),(153,p 0x19316b0a1082),(385,p 0x192d6b0a1082),(539,p 0x325ad6)] ?_
  decide +kernel

theorem step99 : Forces 13 101 4 [1,0,0,2,0,0,0,0,3,0,0,0] [] Required := by
  refine priced 10003 [(233,p 0xcb2c98a4995d33c72906962882),(232,p 0xcb2c98a4974d33c72906962882),(233,p 0xcb2c98a4974d33c72905962882),(465,p 0xcb2c98a4974d33c72905922082),(232,p 0xc98b58f18c60a1082)] ?_
  decide +kernel

end Pure13L101
