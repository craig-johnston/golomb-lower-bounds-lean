import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1566 : Forces 13 101 6 [1,0,2,0,0,4,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f1483162882),(1,p 0x32cb29a641cc3cd1083122082),(1,p 0xcb29a688e730d14840e1882)] ?_
  decide +kernel

theorem step1567 : Forces 13 101 6 [1,5,2,0,0,4,0,0,0,0,0,3] [] Required := by
  refine priced 10001 [(161,p 0x1965955524e62268c41862083102),(323,p 0x1965955320e61e68a41852082902),(322,p 0x1965555320e61e58a41842082102),(162,p 0x196554d11ce61a48841842082102),(645,p 0x195d54d11ce61a48841842082102),(1613,p 0x1955344739c294a),(645,p 0x55344739c294a)] ?_
  decide +kernel

theorem step1568 : Forces 13 101 6 [1,0,2,5,0,4,0,0,0,0,0,3] [] Required := by
  refine priced 10001 [(179,p 0x1965965524e62241481ca3162882),(90,p 0x1965955320e61e39481ca3162882),(18,p 0x1965955320e61e314818a3122082),(788,p 0x1965955320e61a314818a3122082),(90,p 0x196594d320e61a314818a3122082),(18,p 0x196554d320e61a314818a3122082),(376,p 0x196534d320e616294814a3122082),(18,p 0x1965345120e616294814a3122082),(143,p 0x64a52839ce),(359,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step1569 : Forces 13 101 6 [1,0,2,0,5,4,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(333,p 0x1965965524e612728f1c831a3082),(667,p 0x196595d320e610728d1883122082),(667,p 0x195d344f1ce60e1882)] ?_
  decide +kernel

theorem step1570 : Forces 13 101 6 [1,0,2,0,0,4,5,0,0,0,0,3] [] Required := by
  refine priced 10001 [(385,p 0x196594c941c4a0c44d1883122082),(769,p 0x196594c941c4a0c3cd1483122082),(384,p 0x196554c841c420c3c910830e1882),(385,p 0x1965544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step1571 : Forces 13 101 6 [1,0,2,0,0,4,0,5,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x1965931282649cc44d1883162882),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step4469 : Forces 13 101 7 [1,0,2,0,0,4,0,0,5,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step4470 : Forces 13 101 7 [1,6,2,0,0,4,0,0,5,0,0,3] [] Required := by
  refine priced 40 [(1,p 0xcb2629265528e62678e41862083102),(1,p 0xcb2629255324e61e58a41842082102),(6,p 0x32b94a4933c73986922106),(4,p 0xc94a5133c73986922106)] ?_
  decide +kernel

theorem step4471 : Forces 13 101 7 [1,0,2,6,0,4,0,0,5,0,0,3] [] Required := by
  refine priced 16 [(2,p 0xcb2629255324e61e314818a3122082),(1,p 0x1954a52499e39cc18a50e1882)] ?_
  decide +kernel

theorem step4472 : Forces 13 101 7 [1,0,2,0,6,4,0,0,5,0,0,3] [] Required := by
  refine priced 10003 [(522,p 0xcb2629265524e612728f1c831a3082),(150,p 0xcb2629265524e612728d1883162882),(298,p 0xcb262924d11ce60e728b14830e1882),(448,p 0xcae52924cf1ce60e1882),(149,p 0xc94a5111ce70e1882)] ?_
  decide +kernel

theorem step4473 : Forces 13 101 7 [1,0,2,0,0,4,6,0,5,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb262924c941c4a0c3cd1883122082),(1,p 0xcb252924c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step4474 : Forces 13 101 7 [1,0,2,0,0,4,0,6,5,0,0,3] [] Required := by
  refine priced 9999 [(443,p 0xcb2629231482a49cc44d18831a3082),(63,p 0xcb2629231482a49cc44d1883122082),(443,p 0xcb2629231482649cc44d1883122082),(317,p 0x65729492641cc34910830e1882),(316,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step4475 : Forces 13 101 7 [1,0,2,0,0,4,0,0,5,6,0,3] [] Required := by
  refine priced 10002 [(358,p 0xc98b50c5a4caa51cc4cf1c831a3082),(64,p 0xc98b50c5a4caa49cc3cd1883162882),(26,p 0xc98b50c5a4aa641cc3cd1883162882),(64,p 0xc98b50c5a4aa641cc3cd1883122082),(460,p 0xc98b50c5a4aa641cc3cb1083122082),(256,p 0xc98b50c5a4a9e39cc3c910830e1882),(127,p 0xc98b50c5a4a9e39cc34910830e1882),(256,p 0x64c5a889e39cc34910830e1882)] ?_
  decide +kernel

theorem step11184 : Forces 13 101 8 [1,0,2,0,0,4,0,0,5,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step11185 : Forces 13 101 8 [1,7,2,0,0,4,0,0,5,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step11186 : Forces 13 101 8 [1,0,2,7,0,4,0,0,5,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11187 : Forces 13 101 8 [1,0,2,0,7,4,0,0,5,0,6,3] [] Required := by
  refine priced 10000 [(625,p 0x32629265524e612728f1c831a3082),(89,p 0x3262925d324e610728d1883122082),(90,p 0x3262924d11ce60e728910830e1882),(178,p 0x192d492678e730910830e1882),(536,p 0x2e52924cf1ce60e1882)] ?_
  decide +kernel

theorem step11188 : Forces 13 101 8 [1,0,2,0,0,4,7,0,5,0,6,3] [] Required := by
  refine priced 10001 [(1190,p 0x32629254941c4a0c3cd1883122082),(239,p 0x325a924c941c420c3c910830e1882),(476,p 0xa528421018a50e1882)] ?_
  decide +kernel

theorem step11189 : Forces 13 101 8 [1,0,2,0,0,4,0,7,5,0,6,3] [] Required := by
  refine priced 16 [(2,p 0x3262922d482649cc44d1883122082),(1,p 0xe1882)] ?_
  decide +kernel

theorem step11190 : Forces 13 101 8 [1,0,2,0,0,4,0,0,5,7,6,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step4476 : Forces 13 101 7 [1,0,2,0,0,4,0,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step11184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11185⟩, True.intro⟩, step11186⟩, step11187⟩, True.intro⟩, step11188⟩, step11189⟩, True.intro⟩, step11190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1572 : Forces 13 101 6 [1,0,2,0,0,4,0,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step4469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4470⟩, True.intro⟩, step4471⟩, step4472⟩, True.intro⟩, step4473⟩, step4474⟩, True.intro⟩, step4475⟩, step4476⟩, True.intro⟩
  decide +kernel

theorem step1573 : Forces 13 101 6 [1,0,2,0,0,4,0,0,0,5,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a32aa641cc44d1883122082),(1,p 0x19316a2a9a239cc34910830e1882)] ?_
  decide +kernel

theorem step4477 : Forces 13 101 7 [1,0,2,0,0,4,0,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step4478 : Forces 13 101 7 [1,6,2,0,0,4,0,0,0,0,5,3] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step4479 : Forces 13 101 7 [1,0,2,6,0,4,0,0,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step11191 : Forces 13 101 8 [1,0,2,0,6,4,0,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step11192 : Forces 13 101 8 [1,7,2,0,6,4,0,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11193 : Forces 13 101 8 [1,0,2,7,6,4,0,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step11194 : Forces 13 101 8 [1,0,2,0,6,4,7,0,0,0,5,3] [] Required := by
  refine priced 10002 [(129,p 0x32cb2620e310618829120831e3882),(355,p 0x32cae520e250612828f1c831a3082),(677,p 0x195d3210710830b14830e1882),(549,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step55269 : Forces 13 101 10 [1,0,2,0,6,4,0,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55270 : Forces 13 101 10 [1,9,2,0,6,4,0,7,0,0,5,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step55271 : Forces 13 101 10 [1,0,2,9,6,4,0,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step55272 : Forces 13 101 10 [1,0,2,0,6,4,9,7,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55273 : Forces 13 101 10 [1,0,2,0,6,4,0,7,9,0,5,3] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55274 : Forces 13 101 10 [1,0,2,0,6,4,0,7,0,9,5,3] [] Required := by
  refine priced 20 [(2,p 0xc96941320e610728d1883122082),(1,p 0xa92941120e60e728b14830e1882),(1,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step24888 : Forces 13 101 9 [1,0,2,0,6,4,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step55269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55270⟩, True.intro⟩, step55271⟩, True.intro⟩, True.intro⟩, step55272⟩, True.intro⟩, step55273⟩, step55274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11195 : Forces 13 101 8 [1,0,2,0,6,4,0,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24888
  decide +kernel

theorem step55275 : Forces 13 101 10 [1,0,2,0,6,4,0,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55276 : Forces 13 101 10 [1,9,2,0,6,4,0,0,7,0,5,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step55277 : Forces 13 101 10 [1,0,2,9,6,4,0,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step55278 : Forces 13 101 10 [1,0,2,0,6,4,9,0,7,0,5,3] [] Required := by
  refine priced 10002 [(243,p 0x19314932620e290612828f1c831a3082),(382,p 0x19314932520e250612828f1c831a3082),(417,p 0x64c524990838b10830e1882),(521,p 0x529421080e1882)] ?_
  decide +kernel

theorem step55279 : Forces 13 101 10 [1,0,2,0,6,4,0,9,7,0,5,3] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55280 : Forces 13 101 10 [1,0,2,0,6,4,0,0,7,9,5,3] [] Required := by
  refine priced 10000 [(238,p 0x65728e612728f1c831a3082),(952,p 0x4d11ce60e728d14830e1882),(953,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step24889 : Forces 13 101 9 [1,0,2,0,6,4,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step55275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55276⟩, True.intro⟩, step55277⟩, True.intro⟩, True.intro⟩, step55278⟩, step55279⟩, True.intro⟩, step55280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11196 : Forces 13 101 8 [1,0,2,0,6,4,0,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24889
  decide +kernel

theorem step11197 : Forces 13 101 8 [1,0,2,0,6,4,0,0,0,7,5,3] [] Required := by
  refine priced 10000 [(568,p 0x1965320e610728d1883162882),(227,p 0x1955120e610728d14830e1882),(796,p 0x174d120e60e728b14830e1882),(341,p 0x1344f1ce60e1882)] ?_
  decide +kernel

theorem step4480 : Forces 13 101 7 [1,0,2,0,6,4,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step11191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11192⟩, True.intro⟩, step11193⟩, True.intro⟩, True.intro⟩, step11194⟩, step11195⟩, step11196⟩, step11197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4481 : Forces 13 101 7 [1,0,2,0,0,4,6,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x6594c941c4a0c3cd1883122082),(1,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step11198 : Forces 13 101 8 [1,0,2,0,0,4,0,6,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step11199 : Forces 13 101 8 [1,7,2,0,0,4,0,6,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11200 : Forces 13 101 8 [1,0,2,7,0,4,0,6,0,0,5,3] [] Required := by
  refine priced 10002 [(216,p 0x32c98941728e622414820a31a3082),(719,p 0x32c96941320e61e314818a3122082),(72,p 0x32c94941120e61e314818a3122082),(72,p 0x65325282241cc18a5122082),(396,p 0x5d325282241cc18a5122082),(72,p 0x1725292239cc14a50e1882)] ?_
  decide +kernel

theorem step55281 : Forces 13 101 10 [1,0,2,0,7,4,0,6,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55282 : Forces 13 101 10 [1,9,2,0,7,4,0,6,0,0,5,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55283 : Forces 13 101 10 [1,0,2,9,7,4,0,6,0,0,5,3] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step55284 : Forces 13 101 10 [1,0,2,0,7,4,9,6,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55285 : Forces 13 101 10 [1,0,2,0,7,4,0,6,9,0,5,3] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55286 : Forces 13 101 10 [1,0,2,0,7,4,0,6,0,9,5,3] [] Required := by
  refine priced 10 [(1,p 0xc96941320e610728d1883122082),(1,p 0x4c94a088e730910830e1882)] ?_
  decide +kernel

theorem step24890 : Forces 13 101 9 [1,0,2,0,7,4,0,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step55281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55282⟩, True.intro⟩, step55283⟩, True.intro⟩, True.intro⟩, step55284⟩, True.intro⟩, step55285⟩, step55286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11201 : Forces 13 101 8 [1,0,2,0,7,4,0,6,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24890
  decide +kernel

theorem step11202 : Forces 13 101 8 [1,0,2,0,0,4,7,6,0,0,5,3] [] Required := by
  refine priced 10006 [(417,p 0x32c98940c49c624c4d120831e3882),(333,p 0x32a92940949c4a4c3c910830e1882),(167,p 0x194c94a04a4e34910830e1882),(583,p 0x324a522c910830e1882),(167,p 0x2a4a522c910830e1882)] ?_
  decide +kernel

theorem step11203 : Forces 13 101 8 [1,0,2,0,0,4,0,6,7,0,5,3] [] Required := by
  refine priced 16 [(2,p 0x3262922d482649cc44d1883122082),(1,p 0xe1882)] ?_
  decide +kernel

theorem step11204 : Forces 13 101 8 [1,0,2,0,0,4,0,6,0,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step4482 : Forces 13 101 7 [1,0,2,0,0,4,0,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step11198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11199⟩, True.intro⟩, step11200⟩, step11201⟩, True.intro⟩, step11202⟩, True.intro⟩, step11203⟩, step11204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11205 : Forces 13 101 8 [1,0,2,0,0,4,0,0,6,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step11206 : Forces 13 101 8 [1,7,2,0,0,4,0,0,6,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11207 : Forces 13 101 8 [1,0,2,7,0,4,0,0,6,0,5,3] [] Required := by
  refine priced 10002 [(66,p 0x32629265324e62239481ca3162882),(399,p 0x32629265324e61e314818a3122082),(67,p 0x32629255324e61e314818a3122082),(348,p 0x3262924d324e61e314818a3122082),(100,p 0x3262924d320e61e314814a3122082),(216,p 0x3252924d320e61e314814a3122082),(133,p 0x19294926990730f18a4122082),(316,p 0x1929492688e730d14a4122082)] ?_
  decide +kernel

theorem step55287 : Forces 13 101 10 [1,0,2,0,7,4,0,0,6,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55288 : Forces 13 101 10 [1,9,2,0,7,4,0,0,6,0,5,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55289 : Forces 13 101 10 [1,0,2,9,7,4,0,0,6,0,5,3] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step55290 : Forces 13 101 10 [1,0,2,0,7,4,9,0,6,0,5,3] [] Required := by
  refine priced 10002 [(243,p 0x19314932620e290612828f1c831a3082),(382,p 0x19314932520e250612828f1c831a3082),(417,p 0x64c524990838b10830e1882),(521,p 0x529421080e1882)] ?_
  decide +kernel

theorem step55291 : Forces 13 101 10 [1,0,2,0,7,4,0,9,6,0,5,3] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55292 : Forces 13 101 10 [1,0,2,0,7,4,0,0,6,9,5,3] [] Required := by
  refine priced 10000 [(238,p 0x65728e612728f1c831a3082),(952,p 0x4d11ce60e728d14830e1882),(953,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step24891 : Forces 13 101 9 [1,0,2,0,7,4,0,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step55287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55288⟩, True.intro⟩, step55289⟩, True.intro⟩, True.intro⟩, step55290⟩, step55291⟩, True.intro⟩, step55292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11208 : Forces 13 101 8 [1,0,2,0,7,4,0,0,6,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24891
  decide +kernel

theorem step55293 : Forces 13 101 10 [1,0,2,0,0,4,7,0,6,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55294 : Forces 13 101 10 [1,9,2,0,0,4,7,0,6,0,5,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step55295 : Forces 13 101 10 [1,0,2,9,0,4,7,0,6,0,5,3] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step55296 : Forces 13 101 10 [1,0,2,0,9,4,7,0,6,0,5,3] [] Required := by
  refine priced 10001 [(968,p 0x1931492a4a0e250610828d1883122082),(161,p 0xc98a493250710830d1883122082),(484,p 0x64a524990838910830e1882),(322,p 0x294a0e1882)] ?_
  decide +kernel

theorem step55297 : Forces 13 101 10 [1,0,2,0,0,4,7,9,6,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x3262923cb1483122082),(1,p 0x3252923cb14830e1882)] ?_
  decide +kernel

theorem step55298 : Forces 13 101 10 [1,0,2,0,0,4,7,0,6,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step24892 : Forces 13 101 9 [1,0,2,0,0,4,7,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step55293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55294⟩, True.intro⟩, step55295⟩, step55296⟩, True.intro⟩, True.intro⟩, step55297⟩, True.intro⟩, step55298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11209 : Forces 13 101 8 [1,0,2,0,0,4,7,0,6,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24892
  decide +kernel

theorem step11210 : Forces 13 101 8 [1,0,2,0,0,4,0,7,6,0,5,3] [] Required := by
  refine priced 16 [(2,p 0x3262922d482649cc44d1883122082),(1,p 0xe1882)] ?_
  decide +kernel

theorem step11211 : Forces 13 101 8 [1,0,2,0,0,4,0,0,6,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step4483 : Forces 13 101 7 [1,0,2,0,0,4,0,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step11205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11206⟩, True.intro⟩, step11207⟩, step11208⟩, True.intro⟩, step11209⟩, step11210⟩, True.intro⟩, step11211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4484 : Forces 13 101 7 [1,0,2,0,0,4,0,0,0,6,5,3] [] Required := by
  refine priced 10002 [(364,p 0x32caa49cc44d1883122082),(91,p 0x32ca241cc44d1883122082),(454,p 0x32aa241cc44d1883122082),(91,p 0x32aa241cc3cd1883122082),(1000,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step1574 : Forces 13 101 6 [1,0,2,0,0,4,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step4477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4478⟩, True.intro⟩, step4479⟩, step4480⟩, True.intro⟩, step4481⟩, step4482⟩, step4483⟩, step4484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434 : Forces 13 101 5 [1,0,2,0,0,4,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step1566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1567⟩, True.intro⟩, step1568⟩, step1569⟩, True.intro⟩, step1570⟩, step1571⟩, step1572⟩, step1573⟩, step1574⟩, True.intro⟩
  decide +kernel

theorem step1575 : Forces 13 101 6 [1,0,2,0,0,0,4,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f1483162882),(1,p 0x32cb299283913cd1083122082),(1,p 0xcb29a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step1576 : Forces 13 101 6 [1,5,2,0,0,0,4,0,0,0,0,3] [] Required := by
  refine priced 10001 [(161,p 0x1965954a41c9a268c41862083102),(323,p 0x1965954941c89e68a41852082902),(322,p 0x1965554941c89e58a41842082102),(162,p 0x196554c841c79a48841842082102),(645,p 0x195d54c841c79a48841842082102),(1613,p 0x1955321081a294a),(645,p 0x55321081a294a)] ?_
  decide +kernel

theorem step1577 : Forces 13 101 6 [1,0,2,5,0,0,4,0,0,0,0,3] [] Required := by
  refine priced 10001 [(179,p 0x1965964a41c9a241481ca3162882),(90,p 0x1965954941c89e39481ca3162882),(18,p 0x1965954941c89e314818a3122082),(788,p 0x1965954941c89a314818a3122082),(90,p 0x196594c941c89a314818a3122082),(18,p 0x196554c941c89a314818a3122082),(376,p 0x196534c941c896294814a3122082),(18,p 0x1965344841c896294814a3122082),(143,p 0x64a528318c),(215,p 0xc5ac318c),(144,p 0x62d6)] ?_
  decide +kernel

theorem step4485 : Forces 13 101 7 [1,0,2,0,5,0,4,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step4486 : Forces 13 101 7 [1,6,2,0,5,0,4,0,0,0,0,3] [] Required := by
  refine priced 10003 [(88,p 0xcb2cb25a0e4c931478e41862083102),(219,p 0xcb2caa520e44831458a41852082902),(877,p 0xcb2baa4a0e44831458a41852082902),(176,p 0x65755121071e398a),(307,p 0x1955344841c318c),(1184,p 0x195494a4318c)] ?_
  decide +kernel

theorem step4487 : Forces 13 101 7 [1,0,2,6,5,0,4,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step4488 : Forces 13 101 7 [1,0,2,0,5,6,4,0,0,0,0,3] [] Required := by
  refine priced 40 [(2,p 0xcb2cb2620e290614828f1c831e3882),(1,p 0x32caa990838b14830e1882),(1,p 0xcb2aa6420e14840e1882),(1,p 0x32ca6421014840e1882),(1,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step4489 : Forces 13 101 7 [1,0,2,0,5,0,4,6,0,0,0,3] [] Required := by
  refine priced 10001 [(556,p 0xcb2c96940a49c890628d1483162882),(69,p 0xcb2b94940949c890628b1483162882),(1111,p 0xcb2a92940949c88e628b14830e1882),(139,p 0xcaa4a5218c60e1882)] ?_
  decide +kernel

theorem step11212 : Forces 13 101 8 [1,0,2,0,5,0,4,0,6,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step11213 : Forces 13 101 8 [1,7,2,0,5,0,4,0,6,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831468a41852082902),(1,p 0x64a528318c),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step11214 : Forces 13 101 8 [1,0,2,7,5,0,4,0,6,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step11215 : Forces 13 101 8 [1,0,2,0,5,7,4,0,6,0,0,3] [] Required := by
  refine priced 10000 [(500,p 0x659314932620e290614828f1c831e3882),(333,p 0x32c98a493250710830d1083122082),(334,p 0xcae529221080e1882)] ?_
  decide +kernel

theorem step11216 : Forces 13 101 8 [1,0,2,0,5,0,4,7,6,0,0,3] [] Required := by
  refine priced 10000 [(42,p 0x659314918a40c51cb94628f1c83162882),(127,p 0x659314918a40c51c992628f1c83162882),(541,p 0x659314918a40a51c992628f1c83162882),(42,p 0x659314918a40a51c992628f1883162882),(127,p 0x659314918a40a51c990628b1483162882),(742,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step11217 : Forces 13 101 8 [1,0,2,0,5,0,4,0,6,7,0,3] [] Required := by
  refine priced 9998 [(333,p 0x64c5a862d264c41ca94628f1c831a3082),(223,p 0x64c5a862d254941c78e628b1483162882),(888,p 0x64c5a862d24c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step24893 : Forces 13 101 9 [1,0,2,0,5,0,4,0,6,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step24894 : Forces 13 101 9 [1,8,2,0,5,0,4,0,6,0,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step24895 : Forces 13 101 9 [1,0,2,8,5,0,4,0,6,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step24896 : Forces 13 101 9 [1,0,2,0,5,8,4,0,6,0,7,3] [] Required := by
  refine priced 10004 [(370,p 0x19314932620e290612828f1c831a3082),(186,p 0x19314932520e250612828f1c831a3082),(555,p 0x64c524992838b14830e1882),(556,p 0xe1882)] ?_
  decide +kernel

theorem step24897 : Forces 13 101 9 [1,0,2,0,5,0,4,8,6,0,7,3] [] Required := by
  refine priced 10000 [(263,p 0x19314918a40c51ca92628f1883162882),(526,p 0x19314918a40b51c990628d1883162882),(395,p 0xb52888c628910830e1882),(527,p 0xc630910830e1882)] ?_
  decide +kernel

theorem step24898 : Forces 13 101 9 [1,0,2,0,5,0,4,0,6,8,7,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11218 : Forces 13 101 8 [1,0,2,0,5,0,4,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step24893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24894⟩, True.intro⟩, step24895⟩, True.intro⟩, step24896⟩, True.intro⟩, step24897⟩, True.intro⟩, step24898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4490 : Forces 13 101 7 [1,0,2,0,5,0,4,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step11212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11213⟩, True.intro⟩, step11214⟩, True.intro⟩, step11215⟩, True.intro⟩, step11216⟩, True.intro⟩, step11217⟩, step11218⟩, True.intro⟩
  decide +kernel

theorem step4491 : Forces 13 101 7 [1,0,2,0,5,0,4,0,0,6,0,3] [] Required := by
  refine priced 10000 [(714,p 0xc98b51954a41c890628b1483122082),(1429,p 0xc98b5154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11219 : Forces 13 101 8 [1,0,2,0,5,0,4,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step11220 : Forces 13 101 8 [1,7,2,0,5,0,4,0,0,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step11221 : Forces 13 101 8 [1,0,2,7,5,0,4,0,0,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11222 : Forces 13 101 8 [1,0,2,0,5,7,4,0,0,0,6,3] [] Required := by
  refine priced 10002 [(129,p 0x32cb2620e310618829120831e3882),(355,p 0x32cae520e250612828f1c831a3082),(677,p 0x195d3210710830b14830e1882),(549,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step24899 : Forces 13 101 9 [1,0,2,0,5,0,4,7,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step24900 : Forces 13 101 9 [1,8,2,0,5,0,4,7,0,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step24901 : Forces 13 101 9 [1,0,2,8,5,0,4,7,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step24902 : Forces 13 101 9 [1,0,2,0,5,8,4,7,0,0,6,3] [] Required := by
  refine priced 10000 [(833,p 0xcb26250252712930d1883162882),(417,p 0x32992940b10830e1882),(417,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step24903 : Forces 13 101 9 [1,0,2,0,5,0,4,7,8,0,6,3] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c990628d1883162882),(1,p 0xd18c50e1882)] ?_
  decide +kernel

theorem step107158 : Forces 13 101 11 [1,0,2,0,5,0,4,7,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107159 : Forces 13 101 11 [1,10,2,0,5,0,4,7,0,8,6,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step107160 : Forces 13 101 11 [1,0,2,10,5,0,4,7,0,8,6,3] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step107161 : Forces 13 101 11 [1,0,2,0,5,10,4,7,0,8,6,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step107162 : Forces 13 101 11 [1,0,2,0,5,0,4,7,10,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step55299 : Forces 13 101 10 [1,0,2,0,5,0,4,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step107158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107159⟩, True.intro⟩, step107160⟩, True.intro⟩, step107161⟩, True.intro⟩, True.intro⟩, step107162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24904 : Forces 13 101 9 [1,0,2,0,5,0,4,7,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step55299
  decide +kernel

theorem step11223 : Forces 13 101 8 [1,0,2,0,5,0,4,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step24899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24900⟩, True.intro⟩, step24901⟩, True.intro⟩, step24902⟩, True.intro⟩, True.intro⟩, step24903⟩, step24904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24905 : Forces 13 101 9 [1,0,2,0,5,0,4,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step24906 : Forces 13 101 9 [1,8,2,0,5,0,4,0,7,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step24907 : Forces 13 101 9 [1,0,2,8,5,0,4,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step24908 : Forces 13 101 9 [1,0,2,0,5,8,4,0,7,0,6,3] [] Required := by
  refine priced 10004 [(370,p 0x19314932620e290612828f1c831a3082),(186,p 0x19314932520e250612828f1c831a3082),(555,p 0x64c524992838b14830e1882),(556,p 0xe1882)] ?_
  decide +kernel

theorem step24909 : Forces 13 101 9 [1,0,2,0,5,0,4,8,7,0,6,3] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c990628d1883162882),(1,p 0xd18c50e1882)] ?_
  decide +kernel

theorem step24910 : Forces 13 101 9 [1,0,2,0,5,0,4,0,7,8,6,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11224 : Forces 13 101 8 [1,0,2,0,5,0,4,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step24905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24906⟩, True.intro⟩, step24907⟩, True.intro⟩, step24908⟩, True.intro⟩, step24909⟩, True.intro⟩, step24910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24911 : Forces 13 101 9 [1,0,2,0,5,0,4,0,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step24912 : Forces 13 101 9 [1,8,2,0,5,0,4,0,0,7,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step24913 : Forces 13 101 9 [1,0,2,8,5,0,4,0,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step24914 : Forces 13 101 9 [1,0,2,0,5,8,4,0,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step107163 : Forces 13 101 11 [1,0,2,0,5,0,4,8,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107164 : Forces 13 101 11 [1,10,2,0,5,0,4,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step107165 : Forces 13 101 11 [1,0,2,10,5,0,4,8,0,7,6,3] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step107166 : Forces 13 101 11 [1,0,2,0,5,10,4,8,0,7,6,3] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e292612929120831a3082),(104,p 0x64c4a05a4e292612928f1c831a3082),(48,p 0x3262502d2714930f1c831a3082),(19,p 0x19312816938f1c83162882),(200,p 0x19312816938d1883162882),(200,p 0x19312814938d1883162882),(19,p 0x192d2814938d1883162882),(19,p 0xc96940d1483162882),(57,p 0xc96940b1483122082),(38,p 0xc94940b1483122082),(19,p 0xa94940b1483122082),(915,p 0x14948910830e1882)] ?_
  decide +kernel

theorem step107167 : Forces 13 101 11 [1,0,2,0,5,0,4,8,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step55300 : Forces 13 101 10 [1,0,2,0,5,0,4,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step107163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107164⟩, True.intro⟩, step107165⟩, True.intro⟩, step107166⟩, True.intro⟩, True.intro⟩, step107167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24915 : Forces 13 101 9 [1,0,2,0,5,0,4,8,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step55300
  decide +kernel

theorem step24916 : Forces 13 101 9 [1,0,2,0,5,0,4,0,8,7,6,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11225 : Forces 13 101 8 [1,0,2,0,5,0,4,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step24911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24912⟩, True.intro⟩, step24913⟩, True.intro⟩, step24914⟩, True.intro⟩, step24915⟩, step24916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4492 : Forces 13 101 7 [1,0,2,0,5,0,4,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step11219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11220⟩, True.intro⟩, step11221⟩, True.intro⟩, step11222⟩, True.intro⟩, step11223⟩, step11224⟩, step11225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1578 : Forces 13 101 6 [1,0,2,0,5,0,4,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step4485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4486⟩, True.intro⟩, step4487⟩, True.intro⟩, step4488⟩, True.intro⟩, step4489⟩, step4490⟩, step4491⟩, step4492⟩, True.intro⟩
  decide +kernel

theorem step1579 : Forces 13 101 6 [1,0,2,0,0,5,4,0,0,0,0,3] [] Required := by
  refine priced 10001 [(385,p 0x196594c941c4a0c44d1883122082),(769,p 0x196594c941c4a0c3cd1483122082),(384,p 0x196554c841c420c3c910830e1882),(385,p 0x1965544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step1580 : Forces 13 101 6 [1,0,2,0,0,0,4,5,0,0,0,3] [] Required := by
  refine priced 6 [(1,p 0x19657292812939144b1483122082)] ?_
  decide +kernel

end Pure13L101
