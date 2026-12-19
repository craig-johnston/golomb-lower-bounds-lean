import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58697 : Forces 13 101 10 [1,5,0,0,0,0,2,0,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step58698 : Forces 13 101 10 [1,5,9,0,0,0,2,0,0,8,3,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step111121 : Forces 13 101 11 [1,5,0,9,0,0,2,0,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111122 : Forces 13 101 11 [1,5,10,9,0,0,2,0,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step266417 : Forces 13 101 13 [1,5,0,9,10,0,2,0,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266418 : Forces 13 101 13 [1,5,12,9,10,0,2,0,0,8,3,4] [] Required := by
  refine priced 2 [(1,p 0x1344841c398c)] ?_
  decide +kernel

theorem step356188 : Forces 13 101 14 [1,5,0,9,10,12,2,0,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step356189 : Forces 13 101 14 [1,5,13,9,10,12,2,0,0,8,3,4] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step356190 : Forces 13 101 14 [1,5,0,9,10,12,2,13,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step356191 : Forces 13 101 14 [1,5,0,9,10,12,2,0,13,8,3,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step266419 : Forces 13 101 13 [1,5,0,9,10,12,2,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step356188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356190⟩, step356191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356192 : Forces 13 101 14 [1,5,0,9,10,0,2,12,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356193 : Forces 13 101 14 [1,5,13,9,10,0,2,12,0,8,3,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step356194 : Forces 13 101 14 [1,5,0,9,10,13,2,12,0,8,3,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step356195 : Forces 13 101 14 [1,5,0,9,10,0,2,12,13,8,3,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step266420 : Forces 13 101 13 [1,5,0,9,10,0,2,12,0,8,3,4] [] Required := by
  refine splitGap ?_ step356192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356193⟩, True.intro⟩, True.intro⟩, step356194⟩, True.intro⟩, True.intro⟩, step356195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356196 : Forces 13 101 14 [1,5,0,9,10,0,2,0,12,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step356197 : Forces 13 101 14 [1,5,13,9,10,0,2,0,12,8,3,4] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step356198 : Forces 13 101 14 [1,5,0,9,10,13,2,0,12,8,3,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step356199 : Forces 13 101 14 [1,5,0,9,10,0,2,13,12,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step266421 : Forces 13 101 13 [1,5,0,9,10,0,2,0,12,8,3,4] [] Required := by
  refine splitGap ?_ step356196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356197⟩, True.intro⟩, True.intro⟩, step356198⟩, True.intro⟩, step356199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178422 : Forces 13 101 12 [1,5,0,9,10,0,2,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step266417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266418⟩, True.intro⟩, True.intro⟩, step266419⟩, True.intro⟩, step266420⟩, step266421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111123 : Forces 13 101 11 [1,5,0,9,10,0,2,0,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step178422
  decide +kernel

theorem step111124 : Forces 13 101 11 [1,5,0,9,0,10,2,0,0,8,3,4] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step111125 : Forces 13 101 11 [1,5,0,9,0,0,2,10,0,8,3,4] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step111126 : Forces 13 101 11 [1,5,0,9,0,0,2,0,10,8,3,4] [] Required := by
  refine priced 4 [(1,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step58699 : Forces 13 101 10 [1,5,0,9,0,0,2,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step111121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111122⟩, True.intro⟩, step111123⟩, step111124⟩, True.intro⟩, step111125⟩, step111126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111127 : Forces 13 101 11 [1,5,0,0,9,0,2,0,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111128 : Forces 13 101 11 [1,5,10,0,9,0,2,0,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step266422 : Forces 13 101 13 [1,5,0,10,9,0,2,0,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266423 : Forces 13 101 13 [1,5,12,10,9,0,2,0,0,8,3,4] [] Required := by
  refine priced 2 [(1,p 0x1344841c398c)] ?_
  decide +kernel

theorem step266424 : Forces 13 101 13 [1,5,0,10,9,12,2,0,0,8,3,4] [] Required := by
  refine priced 4 [(1,p 0xba2420e1c318818c2),(1,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step356200 : Forces 13 101 14 [1,5,0,10,9,0,2,12,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356201 : Forces 13 101 14 [1,5,13,10,9,0,2,12,0,8,3,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step356202 : Forces 13 101 14 [1,5,0,10,9,13,2,12,0,8,3,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step356203 : Forces 13 101 14 [1,5,0,10,9,0,2,12,13,8,3,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step266425 : Forces 13 101 13 [1,5,0,10,9,0,2,12,0,8,3,4] [] Required := by
  refine splitGap ?_ step356200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356201⟩, True.intro⟩, True.intro⟩, step356202⟩, True.intro⟩, True.intro⟩, step356203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356204 : Forces 13 101 14 [1,5,0,10,9,0,2,0,12,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step356205 : Forces 13 101 14 [1,5,13,10,9,0,2,0,12,8,3,4] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step356206 : Forces 13 101 14 [1,5,0,10,9,13,2,0,12,8,3,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step356207 : Forces 13 101 14 [1,5,0,10,9,0,2,13,12,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step266426 : Forces 13 101 13 [1,5,0,10,9,0,2,0,12,8,3,4] [] Required := by
  refine splitGap ?_ step356204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356205⟩, True.intro⟩, True.intro⟩, step356206⟩, True.intro⟩, step356207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178423 : Forces 13 101 12 [1,5,0,10,9,0,2,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step266422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266423⟩, True.intro⟩, True.intro⟩, step266424⟩, True.intro⟩, step266425⟩, step266426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111129 : Forces 13 101 11 [1,5,0,10,9,0,2,0,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step178423
  decide +kernel

theorem step111130 : Forces 13 101 11 [1,5,0,0,9,10,2,0,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0x2e990838b1c318818c2),(1,p 0x2e890838b1c318818c2),(1,p 0x26890838b1c318818c2),(1,p 0x1344841c2108)] ?_
  decide +kernel

theorem step111131 : Forces 13 101 11 [1,5,0,0,9,0,2,10,0,8,3,4] [] Required := by
  refine priced 9998 [(526,p 0xc98940c49c990628f2c518828c2),(1053,p 0x25290e63091c318818c2),(1053,p 0x4a521cc61218c6),(1052,p 0x4a5218c61218c6),(1579,p 0x2108)] ?_
  decide +kernel

theorem step111132 : Forces 13 101 11 [1,5,0,0,9,0,2,0,10,8,3,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step58700 : Forces 13 101 10 [1,5,0,0,9,0,2,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step111127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111128⟩, step111129⟩, True.intro⟩, step111130⟩, True.intro⟩, step111131⟩, step111132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58701 : Forces 13 101 10 [1,5,0,0,0,9,2,0,0,8,3,4] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step58702 : Forces 13 101 10 [1,5,0,0,0,0,2,9,0,8,3,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step58703 : Forces 13 101 10 [1,5,0,0,0,0,2,0,9,8,3,4] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27085 : Forces 13 101 9 [1,5,0,0,0,0,2,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step58697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58698⟩, step58699⟩, step58700⟩, step58701⟩, True.intro⟩, step58702⟩, step58703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5509 : Forces 13 101 7 [1,0,5,0,0,0,2,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step5510 : Forces 13 101 7 [1,6,5,0,0,0,2,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5511 : Forces 13 101 7 [1,0,5,6,0,0,2,0,0,0,3,4] [] Required := by
  refine priced 10005 [(280,p 0x65964c41c9a2394814a3162882),(217,p 0x6594c941c89e314814a3122082),(776,p 0x6574c941c89e314814a3122082),(187,p 0x32ba64a0e44f18a4122082),(31,p 0x32aa64a0e44b14a4122082),(124,p 0x329a2420e3cb14a40e1882),(31,p 0x529444841c398c)] ?_
  decide +kernel

theorem step27086 : Forces 13 101 9 [1,0,5,0,6,0,2,0,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step111133 : Forces 13 101 11 [1,8,5,0,6,0,2,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111134 : Forces 13 101 11 [1,8,5,10,6,0,2,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step111135 : Forces 13 101 11 [1,8,5,0,6,10,2,0,0,0,3,4] [] Required := by
  refine priced 8 [(2,p 0x194d12107162106),(1,p 0x5d344841c2108),(1,p 0x1344841c2108)] ?_
  decide +kernel

theorem step178424 : Forces 13 101 12 [1,8,5,0,6,0,2,10,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step178425 : Forces 13 101 12 [1,8,5,11,6,0,2,10,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step178426 : Forces 13 101 12 [1,8,5,0,6,11,2,10,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step433616 : Forces 13 101 16 [1,8,5,0,6,0,2,10,11,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step433617 : Forces 13 101 16 [1,8,5,15,6,0,2,10,11,0,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step433618 : Forces 13 101 16 [1,8,5,0,6,15,2,10,11,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step444991 : Forces 13 101 17 [1,8,5,0,6,0,2,10,11,15,3,4] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444992 : Forces 13 101 17 [1,8,5,16,6,0,2,10,11,15,3,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step444993 : Forces 13 101 17 [1,8,5,0,6,16,2,10,11,15,3,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step433619 : Forces 13 101 16 [1,8,5,0,6,0,2,10,11,15,3,4] [] Required := by
  refine splitGap ?_ step444991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444992⟩, True.intro⟩, step444993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407454 : Forces 13 101 15 [1,8,5,0,6,0,2,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step433616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433617⟩, True.intro⟩, step433618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356208 : Forces 13 101 14 [1,8,5,0,6,0,2,10,11,0,3,4] [] Required := by
  refine advance 0 3 ?_ step407454
  decide +kernel

theorem step266427 : Forces 13 101 13 [1,8,5,0,6,0,2,10,11,0,3,4] [] Required := by
  refine advance 1 3 ?_ step356208
  decide +kernel

theorem step178427 : Forces 13 101 12 [1,8,5,0,6,0,2,10,11,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266427
  decide +kernel

theorem step178428 : Forces 13 101 12 [1,8,5,0,6,0,2,10,0,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step111136 : Forces 13 101 11 [1,8,5,0,6,0,2,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step178424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178425⟩, True.intro⟩, step178426⟩, True.intro⟩, True.intro⟩, step178427⟩, step178428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178429 : Forces 13 101 12 [1,8,5,0,6,0,2,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178430 : Forces 13 101 12 [1,8,5,11,6,0,2,0,10,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step178431 : Forces 13 101 12 [1,8,5,0,6,11,2,0,10,0,3,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178432 : Forces 13 101 12 [1,8,5,0,6,0,2,11,10,0,3,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step178433 : Forces 13 101 12 [1,8,5,0,6,0,2,0,10,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step111137 : Forces 13 101 11 [1,8,5,0,6,0,2,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step178429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178430⟩, True.intro⟩, step178431⟩, True.intro⟩, step178432⟩, True.intro⟩, step178433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111138 : Forces 13 101 11 [1,8,5,0,6,0,2,0,0,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step58704 : Forces 13 101 10 [1,8,5,0,6,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step111133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111134⟩, True.intro⟩, step111135⟩, True.intro⟩, step111136⟩, step111137⟩, step111138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27087 : Forces 13 101 9 [1,8,5,0,6,0,2,0,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step58704
  decide +kernel

theorem step27088 : Forces 13 101 9 [1,0,5,8,6,0,2,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step27089 : Forces 13 101 9 [1,0,5,0,6,8,2,0,0,0,3,4] [] Required := by
  refine priced 10002 [(417,p 0x32ca64a0e250610828f1c83162882),(416,p 0x19653250710830b10830e1882),(834,p 0x195d3250710830b10830e1882),(416,p 0xba6890838b10830e1882)] ?_
  decide +kernel

theorem step58705 : Forces 13 101 10 [1,0,5,0,6,0,2,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step58706 : Forces 13 101 10 [1,9,5,0,6,0,2,8,0,0,3,4] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step58707 : Forces 13 101 10 [1,0,5,9,6,0,2,8,0,0,3,4] [] Required := by
  refine priced 10000 [(937,p 0x1964b4a0524e448314398818c3162882),(313,p 0x65725281293911cc5162882)] ?_
  decide +kernel

theorem step58708 : Forces 13 101 10 [1,0,5,0,6,9,2,8,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step58709 : Forces 13 101 10 [1,0,5,0,6,0,2,8,9,0,3,4] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step58710 : Forces 13 101 10 [1,0,5,0,6,0,2,8,0,9,3,4] [] Required := by
  refine priced 10000 [(714,p 0xc98940c49c990628f1c83162882),(238,p 0x94a488e628b14830e1882),(477,p 0x94a4398c10840e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step27090 : Forces 13 101 9 [1,0,5,0,6,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step58705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58706⟩, True.intro⟩, step58707⟩, True.intro⟩, step58708⟩, True.intro⟩, True.intro⟩, step58709⟩, step58710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58711 : Forces 13 101 10 [1,0,5,0,6,0,2,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step178434 : Forces 13 101 12 [1,9,5,0,6,0,2,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178435 : Forces 13 101 12 [1,9,5,11,6,0,2,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266428 : Forces 13 101 13 [1,9,5,0,6,11,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step266429 : Forces 13 101 13 [1,9,5,12,6,11,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step266430 : Forces 13 101 13 [1,9,5,0,6,11,2,12,8,0,3,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step266431 : Forces 13 101 13 [1,9,5,0,6,11,2,0,8,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step178436 : Forces 13 101 12 [1,9,5,0,6,11,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266430⟩, True.intro⟩, step266431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178437 : Forces 13 101 12 [1,9,5,0,6,0,2,11,8,0,3,4] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step178438 : Forces 13 101 12 [1,9,5,0,6,0,2,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111139 : Forces 13 101 11 [1,9,5,0,6,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step178434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178435⟩, True.intro⟩, step178436⟩, True.intro⟩, step178437⟩, True.intro⟩, step178438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58712 : Forces 13 101 10 [1,9,5,0,6,0,2,0,8,0,3,4] [] Required := by
  refine advance 0 2 ?_ step111139
  decide +kernel

theorem step58713 : Forces 13 101 10 [1,0,5,9,6,0,2,0,8,0,3,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step58714 : Forces 13 101 10 [1,0,5,0,6,9,2,0,8,0,3,4] [] Required := by
  refine priced 10001 [(313,p 0x193149264a0e250610828f1483122082),(312,p 0xc98a493250710830f1483122082),(1250,p 0xc96a493250710830b14830e1882),(625,p 0xa1082)] ?_
  decide +kernel

theorem step58715 : Forces 13 101 10 [1,0,5,0,6,0,2,9,8,0,3,4] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step58716 : Forces 13 101 10 [1,0,5,0,6,0,2,0,8,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27091 : Forces 13 101 9 [1,0,5,0,6,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step58711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58712⟩, True.intro⟩, step58713⟩, True.intro⟩, step58714⟩, True.intro⟩, step58715⟩, True.intro⟩, step58716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27092 : Forces 13 101 9 [1,0,5,0,6,0,2,0,0,8,3,4] [] Required := by
  refine priced 10000 [(185,p 0x1964c41c990628f1883162882),(556,p 0x194c941c88e628b1483122082),(740,p 0x174c941c88e628b14830e1882),(556,p 0x1344841c78c628b10830e1882)] ?_
  decide +kernel

theorem step12387 : Forces 13 101 8 [1,0,5,0,6,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step27086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27087⟩, True.intro⟩, step27088⟩, True.intro⟩, step27089⟩, True.intro⟩, step27090⟩, step27091⟩, step27092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5512 : Forces 13 101 7 [1,0,5,0,6,0,2,0,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12387
  decide +kernel

theorem step5513 : Forces 13 101 7 [1,0,5,0,0,6,2,0,0,0,3,4] [] Required := by
  refine priced 20 [(1,p 0x6594c941c4a0c3cf1883122082),(1,p 0x6594c941c4a0c3cd1483122082),(2,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step5514 : Forces 13 101 7 [1,0,5,0,0,0,2,6,0,0,3,4] [] Required := by
  refine priced 10004 [(242,p 0x65931281893934511c83162882),(296,p 0x659312818939344f1883162882),(161,p 0x65525281293913cb1483122082),(699,p 0x653252812939134b10830e1882),(269,p 0xc92948f2c910830e1882),(430,p 0x14a50a1082)] ?_
  decide +kernel

theorem step5515 : Forces 13 101 7 [1,0,5,0,0,0,2,0,6,0,3,4] [] Required := by
  refine priced 10000 [(303,p 0x64c524c9683934cf1c83162882),(379,p 0x64c52499283933cb1483122082),(606,p 0x64c52499283913cb1483122082),(151,p 0x64b52499283913cb10830e1882),(303,p 0xd14a50a1082),(228,p 0x14a50a1082)] ?_
  decide +kernel

theorem step5516 : Forces 13 101 7 [1,0,5,0,0,0,2,0,0,6,3,4] [] Required := by
  refine priced 10001 [(440,p 0x32c98839344f1c83162882),(104,p 0x32c98839144f1883162882),(26,p 0x32c9883913cb1483122082),(674,p 0x2e890838f3cb10830e1882),(699,p 0x26890838f2c910830e1882)] ?_
  decide +kernel

theorem step2100 : Forces 13 101 6 [1,0,5,0,0,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step5509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5510⟩, True.intro⟩, step5511⟩, step5512⟩, step5513⟩, True.intro⟩, step5514⟩, step5515⟩, step5516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5517 : Forces 13 101 7 [1,0,0,5,0,0,2,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step5518 : Forces 13 101 7 [1,6,0,5,0,0,2,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5519 : Forces 13 101 7 [1,0,6,5,0,0,2,0,0,0,3,4] [] Required := by
  refine priced 10005 [(280,p 0x65964c41c9a2394814a3162882),(217,p 0x6594c941c89e314814a3122082),(776,p 0x6574c941c89e314814a3122082),(187,p 0x32ba64a0e44f18a4122082),(31,p 0x32aa64a0e44b14a4122082),(124,p 0x329a2420e3cb14a40e1882),(31,p 0x529444841c398c)] ?_
  decide +kernel

theorem step5520 : Forces 13 101 7 [1,0,0,5,6,0,2,0,0,0,3,4] [] Required := by
  refine priced 10004 [(426,p 0x65964c41c99062883107962882),(425,p 0x65954941c89062873105962882),(213,p 0x6594c941c88e62873105922082),(319,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step5521 : Forces 13 101 7 [1,0,0,5,0,6,2,0,0,0,3,4] [] Required := by
  refine priced 10002 [(169,p 0x65964c41c620c4c829089e3882),(43,p 0x65964c41c620c4c829079a3082),(296,p 0x6594c941c4a0c3c72904922082),(721,p 0x6594c941c420c3c72904922082),(635,p 0x14a50842038a1082),(85,p 0x294a0a1082)] ?_
  decide +kernel

theorem step5522 : Forces 13 101 7 [1,0,0,5,0,0,2,6,0,0,3,4] [] Required := by
  refine priced 9997 [(714,p 0x65931281893934482907962882),(179,p 0x65325281293912c52904922082),(178,p 0xc9294912c52904922082),(179,p 0x5a9418c60a1082),(179,p 0x18c60a1082),(178,p 0xa1082)] ?_
  decide +kernel

theorem step5523 : Forces 13 101 7 [1,0,0,5,0,0,2,0,6,0,3,4] [] Required := by
  refine priced 10004 [(42,p 0x64c524c9883934c929079e3882),(208,p 0x64c524c9883934c82906962882),(250,p 0x64c524b9483933c72905922082),(792,p 0x64c52499283913c62905922082),(791,p 0xa1082)] ?_
  decide +kernel

theorem step5524 : Forces 13 101 7 [1,0,0,5,0,0,2,0,0,6,3,4] [] Required := by
  refine priced 10000 [(741,p 0x32b9483913c72905922082),(370,p 0x3299283913c72905922082),(1111,p 0x26890838f2c529048a1082)] ?_
  decide +kernel

theorem step2101 : Forces 13 101 6 [1,0,0,5,0,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step5517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5518⟩, step5519⟩, True.intro⟩, step5520⟩, step5521⟩, True.intro⟩, step5522⟩, step5523⟩, step5524⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
