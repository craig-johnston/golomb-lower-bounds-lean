import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1584 : Forces 13 101 6 [1,0,2,0,0,0,0,4,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f1483162882),(1,p 0x32cb24a504d13cd1083122082),(1,p 0xcb299294113cd14840e1882)] ?_
  decide +kernel

theorem step1585 : Forces 13 101 6 [1,5,2,0,0,0,0,4,0,0,0,3] [] Required := by
  refine priced 10001 [(161,p 0x1965929282a9a268c41862083102),(323,p 0x1965929282689e68a41852082902),(322,p 0x1965529282689e58a41842082102),(162,p 0x1965525282279a48841842082102),(645,p 0x195d525282279a48841842082102),(1613,p 0x195494a479a294a),(645,p 0x5494a479a294a)] ?_
  decide +kernel

theorem step1586 : Forces 13 101 6 [1,0,2,5,0,0,0,4,0,0,0,3] [] Required := by
  refine priced 10001 [(179,p 0x1965931282a9a241481ca3162882),(90,p 0x1965929282689e39481ca3162882),(18,p 0x1965929282689e314818a3122082),(788,p 0x1965929282689a314818a3122082),(90,p 0x1965925282689a314818a3122082),(18,p 0x1965525282689a314818a3122082),(376,p 0x19653252826896294814a3122082),(18,p 0x659252922896294814a3122082),(143,p 0x19294a1e318c),(215,p 0x316b1e318c),(144,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step4509 : Forces 13 101 7 [1,0,2,0,5,0,0,4,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step4510 : Forces 13 101 7 [1,6,2,0,5,0,0,4,0,0,0,3] [] Required := by
  refine priced 33 [(1,p 0xcb2c9894154c831468c41852082902),(1,p 0xcb2c9694134c831468c41852082902),(1,p 0xcb2c9694134c831468a41852082902),(4,p 0xcaa4a524463182108),(3,p 0x5ca528318c)] ?_
  decide +kernel

theorem step4511 : Forces 13 101 7 [1,0,2,6,5,0,0,4,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step4512 : Forces 13 101 7 [1,0,2,0,5,6,0,4,0,0,0,3] [] Required := by
  refine priced 10000 [(789,p 0xcb2c98941324e610728d1883162882),(132,p 0xcb2a92941120e610728b14830e1882),(526,p 0xcb2a92941120e60e728b10830e1882),(132,p 0xcaa4a521ce70e1882),(132,p 0x3252941ce70e1882)] ?_
  decide +kernel

theorem step4513 : Forces 13 101 7 [1,0,2,0,5,0,6,4,0,0,0,3] [] Required := by
  refine priced 10001 [(556,p 0xcb2c96940a49c890628d1483162882),(69,p 0xcb2b94940949c890628b1483162882),(1111,p 0xcb2a92940949c88e628b14830e1882),(139,p 0xcaa4a5218c60e1882)] ?_
  decide +kernel

theorem step4514 : Forces 13 101 7 [1,0,2,0,5,0,0,4,6,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2629231482a990628d1883162882),(167,p 0x62d64d11cc50e1882)] ?_
  decide +kernel

theorem step4515 : Forces 13 101 7 [1,0,2,0,5,0,0,4,0,6,0,3] [] Required := by
  refine priced 10001 [(96,p 0xc98b51931282a992628d1883162882),(769,p 0xc98b51931282a890628d1883162882),(193,p 0xc98b515252822890628b14830e1882),(577,p 0xc98b5094a489e318a10840e1882)] ?_
  decide +kernel

theorem step11268 : Forces 13 101 8 [1,0,2,0,5,0,0,4,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step11269 : Forces 13 101 8 [1,7,2,0,5,0,0,4,0,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step11270 : Forces 13 101 8 [1,0,2,7,5,0,0,4,0,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step24936 : Forces 13 101 9 [1,0,2,0,5,7,0,4,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step24937 : Forces 13 101 9 [1,8,2,0,5,7,0,4,0,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step24938 : Forces 13 101 9 [1,0,2,8,5,7,0,4,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step24939 : Forces 13 101 9 [1,0,2,0,5,7,8,4,0,0,6,3] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step24940 : Forces 13 101 9 [1,0,2,0,5,7,0,4,8,0,6,3] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step24941 : Forces 13 101 9 [1,0,2,0,5,7,0,4,0,8,6,3] [] Required := by
  refine priced 9998 [(542,p 0xc98941320e610728d1883162882),(301,p 0xc98941320e610728d1883122082),(723,p 0xa92941120e60e728b10830e1882),(241,p 0x4a5220e70e1882)] ?_
  decide +kernel

theorem step11271 : Forces 13 101 8 [1,0,2,0,5,7,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step24936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24937⟩, True.intro⟩, step24938⟩, True.intro⟩, True.intro⟩, step24939⟩, True.intro⟩, step24940⟩, step24941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24942 : Forces 13 101 9 [1,0,2,0,5,0,7,4,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step24943 : Forces 13 101 9 [1,8,2,0,5,0,7,4,0,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step24944 : Forces 13 101 9 [1,0,2,8,5,0,7,4,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step24945 : Forces 13 101 9 [1,0,2,0,5,8,7,4,0,0,6,3] [] Required := by
  refine priced 10000 [(833,p 0xcb26250252712930d1883162882),(417,p 0x32992940b10830e1882),(417,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step24946 : Forces 13 101 9 [1,0,2,0,5,0,7,4,8,0,6,3] [] Required := by
  refine priced 10000 [(263,p 0x19314918a40c51ca92628f1883162882),(526,p 0x19314918a40b51c990628d1883162882),(395,p 0xb52888c628910830e1882),(527,p 0xc630910830e1882)] ?_
  decide +kernel

theorem step24947 : Forces 13 101 9 [1,0,2,0,5,0,7,4,0,8,6,3] [] Required := by
  refine priced 10002 [(741,p 0xc98940a49c890628d1883162882),(92,p 0xb94940949c890628b14830e1882),(556,p 0x5494a088e628b14830e1882),(370,p 0x12948d18c50e1882)] ?_
  decide +kernel

theorem step11272 : Forces 13 101 8 [1,0,2,0,5,0,7,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step24942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24943⟩, True.intro⟩, step24944⟩, True.intro⟩, step24945⟩, True.intro⟩, True.intro⟩, step24946⟩, step24947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11273 : Forces 13 101 8 [1,0,2,0,5,0,0,4,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11274 : Forces 13 101 8 [1,0,2,0,5,0,0,4,0,7,6,3] [] Required := by
  refine priced 10001 [(686,p 0x1931282a890628d1883162882),(98,p 0x1931282a890628d1883122082),(589,p 0x1525282288e628b14830e1882),(392,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step4516 : Forces 13 101 7 [1,0,2,0,5,0,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step11268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11269⟩, True.intro⟩, step11270⟩, True.intro⟩, step11271⟩, step11272⟩, True.intro⟩, step11273⟩, step11274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1587 : Forces 13 101 6 [1,0,2,0,5,0,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step4509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4510⟩, True.intro⟩, step4511⟩, True.intro⟩, step4512⟩, step4513⟩, True.intro⟩, step4514⟩, step4515⟩, step4516⟩, True.intro⟩
  decide +kernel

theorem step1588 : Forces 13 101 6 [1,0,2,0,0,5,0,4,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x1965931282649cc44d1883162882),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step1589 : Forces 13 101 6 [1,0,2,0,0,0,5,4,0,0,0,3] [] Required := by
  refine priced 6 [(1,p 0x19657292812939144b1483122082)] ?_
  decide +kernel

theorem step1590 : Forces 13 101 6 [1,0,2,0,0,0,0,4,5,0,0,3] [] Required := by
  refine priced 10000 [(74,p 0x1964c52462905d54d318831a3082),(148,p 0x1964c52462905534cd1883162882),(297,p 0x1964c524629055344d1483162882),(148,p 0x1964c52462904d344d1483162882),(370,p 0x1964c52462904d344d1483122082),(222,p 0x18b58f34b10840e1882),(371,p 0x18b58f34b10840a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step1591 : Forces 13 101 6 [1,0,2,0,0,0,0,4,0,5,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a32625055144d1883162882),(1,p 0x19316a2a4a5045134b14830e1882),(1,p 0x19316a2a4a5045134910830e1882)] ?_
  decide +kernel

theorem step4517 : Forces 13 101 7 [1,0,2,0,0,0,0,4,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step4518 : Forces 13 101 7 [1,6,2,0,0,0,0,4,0,0,5,3] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step4519 : Forces 13 101 7 [1,0,2,6,0,0,0,4,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step11275 : Forces 13 101 8 [1,0,2,0,6,0,0,4,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step11276 : Forces 13 101 8 [1,7,2,0,6,0,0,4,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11277 : Forces 13 101 8 [1,0,2,7,6,0,0,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step55343 : Forces 13 101 10 [1,0,2,0,6,7,0,4,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55344 : Forces 13 101 10 [1,9,2,0,6,7,0,4,0,0,5,3] [] Required := by
  refine priced 9997 [(98,p 0x1964c4a0a92730939489041862083102),(784,p 0x1964b4a0990730839468c41852082902),(196,p 0x65325282241cc1ce5162106),(2157,p 0x5494a439ce)] ?_
  decide +kernel

theorem step55345 : Forces 13 101 10 [1,0,2,9,6,7,0,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step55346 : Forces 13 101 10 [1,0,2,0,6,7,9,4,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step55347 : Forces 13 101 10 [1,0,2,0,6,7,0,4,9,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step107194 : Forces 13 101 11 [1,0,2,0,6,7,0,4,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step107195 : Forces 13 101 11 [1,10,2,0,6,7,0,4,0,9,5,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107196 : Forces 13 101 11 [1,0,2,10,6,7,0,4,0,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step107197 : Forces 13 101 11 [1,0,2,0,6,7,10,4,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step107198 : Forces 13 101 11 [1,0,2,0,6,7,0,4,10,9,5,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step55348 : Forces 13 101 10 [1,0,2,0,6,7,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step107194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107195⟩, True.intro⟩, step107196⟩, True.intro⟩, True.intro⟩, step107197⟩, True.intro⟩, step107198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24948 : Forces 13 101 9 [1,0,2,0,6,7,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step55343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55344⟩, True.intro⟩, step55345⟩, True.intro⟩, True.intro⟩, step55346⟩, True.intro⟩, step55347⟩, step55348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11278 : Forces 13 101 8 [1,0,2,0,6,7,0,4,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24948
  decide +kernel

theorem step55349 : Forces 13 101 10 [1,0,2,0,6,0,7,4,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55350 : Forces 13 101 10 [1,9,2,0,6,0,7,4,0,0,5,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step55351 : Forces 13 101 10 [1,0,2,9,6,0,7,4,0,0,5,3] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step55352 : Forces 13 101 10 [1,0,2,0,6,9,7,4,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55353 : Forces 13 101 10 [1,0,2,0,6,0,7,4,9,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step107199 : Forces 13 101 11 [1,0,2,0,6,0,7,4,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107200 : Forces 13 101 11 [1,10,2,0,6,0,7,4,0,9,5,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step107201 : Forces 13 101 11 [1,0,2,10,6,0,7,4,0,9,5,3] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step107202 : Forces 13 101 11 [1,0,2,0,6,10,7,4,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step107203 : Forces 13 101 11 [1,0,2,0,6,0,7,4,10,9,5,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step55354 : Forces 13 101 10 [1,0,2,0,6,0,7,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step107199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107200⟩, True.intro⟩, step107201⟩, True.intro⟩, step107202⟩, True.intro⟩, True.intro⟩, step107203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24949 : Forces 13 101 9 [1,0,2,0,6,0,7,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step55349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55350⟩, True.intro⟩, step55351⟩, True.intro⟩, step55352⟩, True.intro⟩, True.intro⟩, step55353⟩, step55354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11279 : Forces 13 101 8 [1,0,2,0,6,0,7,4,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24949
  decide +kernel

theorem step11280 : Forces 13 101 8 [1,0,2,0,6,0,0,4,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11281 : Forces 13 101 8 [1,0,2,0,6,0,0,4,0,7,5,3] [] Required := by
  refine priced 10000 [(357,p 0x1931282a990628d1883162882),(357,p 0x1931282a890628d1883162882),(357,p 0x1525282288e628b14830e1882),(715,p 0x1325282278c628910830e1882)] ?_
  decide +kernel

theorem step4520 : Forces 13 101 7 [1,0,2,0,6,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step11275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11276⟩, True.intro⟩, step11277⟩, True.intro⟩, step11278⟩, step11279⟩, True.intro⟩, step11280⟩, step11281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4521 : Forces 13 101 7 [1,0,2,0,0,6,0,4,0,0,5,3] [] Required := by
  refine priced 10000 [(833,p 0x65931282649cc44d1883162882),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step11282 : Forces 13 101 8 [1,0,2,0,0,0,6,4,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step11283 : Forces 13 101 8 [1,7,2,0,0,0,6,4,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11284 : Forces 13 101 8 [1,0,2,7,0,0,6,4,0,0,5,3] [] Required := by
  refine priced 10000 [(409,p 0x32c98940c49cba2414820a31a3082),(46,p 0x32a92940949c89a294814a3122082),(909,p 0x32a92940949c896294814a3122082),(45,p 0x6494a4896294814a30e1882)] ?_
  decide +kernel

theorem step55355 : Forces 13 101 10 [1,0,2,0,7,0,6,4,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55356 : Forces 13 101 10 [1,9,2,0,7,0,6,4,0,0,5,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step55357 : Forces 13 101 10 [1,0,2,9,7,0,6,4,0,0,5,3] [] Required := by
  refine priced 10000 [(411,p 0x1964c4a0524e4c8314318818c3162882),(222,p 0x1964c4a04a4e4c8314318818c3162882),(126,p 0xcb25a50252722418a18c4162882),(159,p 0x657292812939120c5162882),(601,p 0x32992941118c50e1882),(32,p 0xca64a5018c60e1882),(31,p 0x2a4a5218c60e1882)] ?_
  decide +kernel

theorem step55358 : Forces 13 101 10 [1,0,2,0,7,9,6,4,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55359 : Forces 13 101 10 [1,0,2,0,7,0,6,4,9,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step173662 : Forces 13 101 12 [1,0,2,0,7,0,6,4,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step173663 : Forces 13 101 12 [1,11,2,0,7,0,6,4,0,9,5,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step173664 : Forces 13 101 12 [1,0,2,11,7,0,6,4,0,9,5,3] [] Required := by
  refine priced 10000 [(411,p 0x64c4a0524e4c8314318818c3162882),(222,p 0x64c4a04a4e4c8314318818c3162882),(126,p 0x325a50252722418a18c4162882),(159,p 0x17292812939120c5162882),(601,p 0x992941118c50e1882),(32,p 0x264a5018c60e1882),(31,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step173665 : Forces 13 101 12 [1,0,2,0,7,11,6,4,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step173666 : Forces 13 101 12 [1,0,2,0,7,0,6,4,11,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step107204 : Forces 13 101 11 [1,0,2,0,7,0,6,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step173662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step173663⟩, True.intro⟩, step173664⟩, True.intro⟩, step173665⟩, True.intro⟩, True.intro⟩, step173666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55360 : Forces 13 101 10 [1,0,2,0,7,0,6,4,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step107204
  decide +kernel

theorem step24950 : Forces 13 101 9 [1,0,2,0,7,0,6,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step55355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55356⟩, True.intro⟩, step55357⟩, True.intro⟩, step55358⟩, True.intro⟩, True.intro⟩, step55359⟩, step55360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11285 : Forces 13 101 8 [1,0,2,0,7,0,6,4,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24950
  decide +kernel

theorem step11286 : Forces 13 101 8 [1,0,2,0,0,7,6,4,0,0,5,3] [] Required := by
  refine priced 10006 [(417,p 0x32c98940c49c624c4d120831e3882),(333,p 0x32a92940949c4a4c3c910830e1882),(167,p 0x194c94a04a4e34910830e1882),(583,p 0x324a522c910830e1882),(167,p 0x2a4a522c910830e1882)] ?_
  decide +kernel

theorem step11287 : Forces 13 101 8 [1,0,2,0,0,0,6,4,7,0,5,3] [] Required := by
  refine priced 10005 [(560,p 0x326292314818a3954cf1c83162882),(224,p 0x326292314816a39344b1483162882),(261,p 0x14a5112c910830e1882),(186,p 0xf2c910830e1882),(299,p 0x2c910830e1882),(186,p 0x14a50e1882)] ?_
  decide +kernel

theorem step11288 : Forces 13 101 8 [1,0,2,0,0,0,6,4,0,7,5,3] [] Required := by
  refine priced 10003 [(76,p 0x1931281893934512083162882),(606,p 0x19312818939344f1883162882),(341,p 0x12949134910830e1882),(795,p 0x12948f2c910830e1882),(796,p 0x294a)] ?_
  decide +kernel

theorem step4522 : Forces 13 101 7 [1,0,2,0,0,0,6,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step11282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11283⟩, True.intro⟩, step11284⟩, step11285⟩, step11286⟩, True.intro⟩, True.intro⟩, step11287⟩, step11288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4523 : Forces 13 101 7 [1,0,2,0,0,0,0,4,6,0,5,3] [] Required := by
  refine priced 10004 [(125,p 0x64c52462905534cd1883162882),(722,p 0x64c52462904d344d1883162882),(125,p 0x64c52462904d344b1483122082),(7,p 0x64c52462904d34491083122082),(103,p 0x64c52462904d13491083122082),(8,p 0x64c5245a904d13491083122082),(77,p 0x52944d12c91083122082),(326,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step4524 : Forces 13 101 7 [1,0,2,0,0,0,0,4,0,6,5,3] [] Required := by
  refine priced 16 [(1,p 0x32625055144d1883162882),(2,p 0x2a4a5045134b10830e1882)] ?_
  decide +kernel

theorem step1592 : Forces 13 101 6 [1,0,2,0,0,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step4517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4518⟩, True.intro⟩, step4519⟩, step4520⟩, step4521⟩, step4522⟩, True.intro⟩, step4523⟩, step4524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436 : Forces 13 101 5 [1,0,2,0,0,0,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step1584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1585⟩, True.intro⟩, step1586⟩, step1587⟩, step1588⟩, step1589⟩, True.intro⟩, step1590⟩, step1591⟩, step1592⟩, True.intro⟩
  decide +kernel

theorem step1593 : Forces 13 101 6 [1,0,2,0,0,0,0,0,4,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f1483162882),(1,p 0x32c98a4934d13cd1083122082),(1,p 0x3262944d13cd14840e1882)] ?_
  decide +kernel

theorem step1594 : Forces 13 101 6 [1,5,2,0,0,0,0,0,4,0,0,3] [] Required := by
  refine priced 10001 [(161,p 0x1964c524aaa9a268c41862083102),(323,p 0x1964c524aa689e68a41852082902),(322,p 0x1964a524aa689e58a41842082102),(162,p 0x1964a5249a279a48841842082102),(645,p 0x195ca5249a279a48841842082102),(1613,p 0x19294a2279a294a),(645,p 0x294a2279a294a)] ?_
  decide +kernel

theorem step1595 : Forces 13 101 6 [1,0,2,5,0,0,0,0,4,0,0,3] [] Required := by
  refine priced 10001 [(179,p 0x1964c524caa9a241481ca3162882),(90,p 0x1964c524aa689e39481ca3162882),(18,p 0x1964c524aa689e314818a3122082),(788,p 0x1964c524aa689a314818a3122082),(90,p 0x1964c5249a689a314818a3122082),(18,p 0x1964a5249a689a314818a3122082),(376,p 0x64c5289a6896294814a3122082),(18,p 0x64c5288a2896294814a3122082),(143,p 0x19294a1e318c),(215,p 0x316b1e318c),(144,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step4525 : Forces 13 101 7 [1,0,2,0,5,0,0,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step4526 : Forces 13 101 7 [1,6,2,0,5,0,0,0,4,0,0,3] [] Required := by
  refine priced 10002 [(100,p 0xcb262926554c931468c41852082902),(469,p 0xcb262926554c831468c41852082902),(100,p 0xcb262925d54c831468c41852082902),(368,p 0xcb2629255344731468a41852082902),(435,p 0x19294a2279a318a),(401,p 0x64a52879a318a),(435,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step4527 : Forces 13 101 7 [1,0,2,6,5,0,0,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step4528 : Forces 13 101 7 [1,0,2,0,5,6,0,0,4,0,0,3] [] Required := by
  refine priced 10003 [(522,p 0xcb2629265524e612728f1c831a3082),(150,p 0xcb2629265524e612728d1883162882),(298,p 0xcb262924d11ce60e728b14830e1882),(448,p 0xcae52924cf1ce60e1882),(149,p 0xc94a5111ce70e1882)] ?_
  decide +kernel

theorem step11289 : Forces 13 101 8 [1,0,2,0,5,0,6,0,4,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step11290 : Forces 13 101 8 [1,7,2,0,5,0,6,0,4,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831468a41852082902),(1,p 0x64a528318c),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step11291 : Forces 13 101 8 [1,0,2,7,5,0,6,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step11292 : Forces 13 101 8 [1,0,2,0,5,7,6,0,4,0,0,3] [] Required := by
  refine priced 10000 [(286,p 0x659314932620e2d0614828f1c831a3082),(428,p 0x659314932520e250612828f1c831a3082),(476,p 0x65729490e1882),(239,p 0x316b0e1882)] ?_
  decide +kernel

theorem step11293 : Forces 13 101 8 [1,0,2,0,5,0,6,7,4,0,0,3] [] Required := by
  refine priced 10000 [(42,p 0x659314918a40c51cb94628f1c83162882),(127,p 0x659314918a40c51c992628f1c83162882),(541,p 0x659314918a40a51c992628f1c83162882),(42,p 0x659314918a40a51c992628f1883162882),(127,p 0x659314918a40a51c990628b1483162882),(742,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step11294 : Forces 13 101 8 [1,0,2,0,5,0,6,0,4,7,0,3] [] Required := by
  refine priced 9998 [(333,p 0x64c5a862d264c41ca94628f1c831a3082),(223,p 0x64c5a862d254941c78e628b1483162882),(888,p 0x64c5a862d24c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step24951 : Forces 13 101 9 [1,0,2,0,5,0,6,0,4,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step24952 : Forces 13 101 9 [1,8,2,0,5,0,6,0,4,0,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step24953 : Forces 13 101 9 [1,0,2,8,5,0,6,0,4,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step24954 : Forces 13 101 9 [1,0,2,0,5,8,6,0,4,0,7,3] [] Required := by
  refine priced 10004 [(667,p 0x1931492e520e250612828f1c83162882),(222,p 0xc98a493250710830b14830e1882),(167,p 0x64c524992838b14830e1882),(222,p 0x64b524992838910830e1882),(555,p 0x294a0e1882)] ?_
  decide +kernel

theorem step24955 : Forces 13 101 9 [1,0,2,0,5,0,6,8,4,0,7,3] [] Required := by
  refine priced 10000 [(263,p 0x19314918a40c51ca92628f1883162882),(526,p 0x19314918a40b51c990628d1883162882),(395,p 0xb52888c628910830e1882),(527,p 0xc630910830e1882)] ?_
  decide +kernel

theorem step24956 : Forces 13 101 9 [1,0,2,0,5,0,6,0,4,8,7,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11295 : Forces 13 101 8 [1,0,2,0,5,0,6,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step24951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24952⟩, True.intro⟩, step24953⟩, True.intro⟩, step24954⟩, True.intro⟩, step24955⟩, True.intro⟩, step24956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4529 : Forces 13 101 7 [1,0,2,0,5,0,6,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step11289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11290⟩, True.intro⟩, step11291⟩, True.intro⟩, step11292⟩, True.intro⟩, step11293⟩, True.intro⟩, step11294⟩, step11295⟩, True.intro⟩
  decide +kernel

theorem step4530 : Forces 13 101 7 [1,0,2,0,5,0,0,6,4,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2629231482a990628d1883162882),(167,p 0x62d64d11cc50e1882)] ?_
  decide +kernel

theorem step4531 : Forces 13 101 7 [1,0,2,0,5,0,0,0,4,6,0,3] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4aa688e628b1483122082)] ?_
  decide +kernel

theorem step11296 : Forces 13 101 8 [1,0,2,0,5,0,0,0,4,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step11297 : Forces 13 101 8 [1,7,2,0,5,0,0,0,4,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step11298 : Forces 13 101 8 [1,0,2,7,5,0,0,0,4,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11299 : Forces 13 101 8 [1,0,2,0,5,7,0,0,4,0,6,3] [] Required := by
  refine priced 10002 [(385,p 0x32629265524e612728f1c831a3082),(256,p 0x32629265524e612728d1883162882),(256,p 0x3262924d31ce60e728b14830e1882),(257,p 0x3262924d11ce60e728b14830e1882),(513,p 0x14a5111ce70e1882)] ?_
  decide +kernel

theorem step24957 : Forces 13 101 9 [1,0,2,0,5,0,7,0,4,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step24958 : Forces 13 101 9 [1,8,2,0,5,0,7,0,4,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step24959 : Forces 13 101 9 [1,0,2,8,5,0,7,0,4,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step24960 : Forces 13 101 9 [1,0,2,0,5,8,7,0,4,0,6,3] [] Required := by
  refine priced 10004 [(667,p 0x1931492e520e250612828f1c83162882),(222,p 0xc98a493250710830b14830e1882),(167,p 0x64c524992838b14830e1882),(222,p 0x64b524992838910830e1882),(555,p 0x294a0e1882)] ?_
  decide +kernel

theorem step24961 : Forces 13 101 9 [1,0,2,0,5,0,7,8,4,0,6,3] [] Required := by
  refine priced 10000 [(263,p 0x19314918a40c51ca92628f1883162882),(526,p 0x19314918a40b51c990628d1883162882),(395,p 0xb52888c628910830e1882),(527,p 0xc630910830e1882)] ?_
  decide +kernel

theorem step24962 : Forces 13 101 9 [1,0,2,0,5,0,7,0,4,8,6,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11300 : Forces 13 101 8 [1,0,2,0,5,0,7,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step24957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24958⟩, True.intro⟩, step24959⟩, True.intro⟩, step24960⟩, True.intro⟩, step24961⟩, True.intro⟩, step24962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11301 : Forces 13 101 8 [1,0,2,0,5,0,0,7,4,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11302 : Forces 13 101 8 [1,0,2,0,5,0,0,0,4,7,6,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step4532 : Forces 13 101 7 [1,0,2,0,5,0,0,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step11296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11297⟩, True.intro⟩, step11298⟩, True.intro⟩, step11299⟩, step11300⟩, step11301⟩, True.intro⟩, step11302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1596 : Forces 13 101 6 [1,0,2,0,5,0,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step4525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4526⟩, True.intro⟩, step4527⟩, True.intro⟩, step4528⟩, step4529⟩, step4530⟩, True.intro⟩, step4531⟩, step4532⟩, True.intro⟩
  decide +kernel

end Pure13L101
