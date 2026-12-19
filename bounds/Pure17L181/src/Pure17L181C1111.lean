import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90626 : Forces 17 181 15 [1,3,0,0,12,0,0,9,0,10,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step90627 : Forces 17 181 15 [1,3,14,0,12,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step114204 : Forces 17 181 16 [1,3,0,14,12,0,0,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c989417549314398834618830c2),(4,p 0x430a0c58d628c969417548314398834618830c2),(12,p 0x4309cc58d628c9694154c8314398834518828c2),(8,p 0x216cc62c63145ca4a09a2398a24418820c2),(4,p 0x36c98c58a4a489e318a1c318818c2),(2,p 0x36631825291e318c1c318818c2)] ?_
  decide +kernel

theorem step114205 : Forces 17 181 16 [1,3,15,14,12,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144839 : Forces 17 181 17 [1,3,0,14,12,15,0,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c834618830c2),(4,p 0x2185062c6b1464b4a0b94730839439c834618830c2),(12,p 0x2184e62c6b1464b4a0a92730839439c834518828c2),(8,p 0x10b66316318a2e52504c839839ca24418820c2),(4,p 0xdb2631629292239cc1c318818c2),(2,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step144840 : Forces 17 181 17 [1,3,16,14,12,15,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step167454 : Forces 17 181 18 [1,3,0,14,12,15,16,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167455 : Forces 17 181 18 [1,3,17,14,12,15,16,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 31 ?_
  decide +kernel

theorem step167456 : Forces 17 181 18 [1,3,0,14,12,15,16,9,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step167457 : Forces 17 181 18 [1,3,0,14,12,15,16,9,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167458 : Forces 17 181 18 [1,3,0,14,12,15,16,9,0,10,8,0,17,6,5,2] [] Required := by
  refine priced 10007 [(455,p 0x10a0c590628c98940b49c524c34618830c2),(1136,p 0x19318b2a4a5024318818c2)] ?_
  decide +kernel

theorem step144841 : Forces 17 181 17 [1,3,0,14,12,15,16,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167456⟩, True.intro⟩, True.intro⟩, step167457⟩, step167458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144842 : Forces 17 181 17 [1,3,0,14,12,15,0,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step144843 : Forces 17 181 17 [1,3,0,14,12,15,0,9,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x10a0d6106ac7b5464c4a0b92730839441c834618830c2),(2000,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step144844 : Forces 17 181 17 [1,3,0,14,12,15,0,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114206 : Forces 17 181 16 [1,3,0,14,12,15,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144841⟩, True.intro⟩, step144842⟩, True.intro⟩, True.intro⟩, step144843⟩, step144844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144845 : Forces 17 181 17 [1,3,0,14,12,0,15,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144846 : Forces 17 181 17 [1,3,16,14,12,0,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167459 : Forces 17 181 18 [1,3,0,14,12,16,15,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167460 : Forces 17 181 18 [1,3,17,14,12,16,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 31 ?_
  decide +kernel

theorem step167461 : Forces 17 181 18 [1,3,0,14,12,16,15,9,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step167462 : Forces 17 181 18 [1,3,0,14,12,16,15,9,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167463 : Forces 17 181 18 [1,3,0,14,12,16,15,9,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step144847 : Forces 17 181 17 [1,3,0,14,12,16,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167461⟩, True.intro⟩, True.intro⟩, step167462⟩, step167463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144848 : Forces 17 181 17 [1,3,0,14,12,0,15,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step144849 : Forces 17 181 17 [1,3,0,14,12,0,15,9,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144850 : Forces 17 181 17 [1,3,0,14,12,0,15,9,0,10,8,0,16,6,5,2] [] Required := by
  refine priced 9999 [(196,p 0x85062c731464b4a05a4e4c8314418834618830c2),(294,p 0x85062c6b1464b4a05a4e4c8314398834518828c2),(98,p 0x84e62c63145cb4a0524e44831431882c518828c2),(1275,p 0xc98c59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step114207 : Forces 17 181 16 [1,3,0,14,12,0,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144846⟩, True.intro⟩, True.intro⟩, step144847⟩, True.intro⟩, True.intro⟩, step144848⟩, True.intro⟩, True.intro⟩, step144849⟩, step144850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114208 : Forces 17 181 16 [1,3,0,14,12,0,0,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2185062c7314318918c417549314418834618830c2),(555,p 0x42c98c58c62889e318a24418820c2)] ?_
  decide +kernel

theorem step114209 : Forces 17 181 16 [1,3,0,14,12,0,0,9,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 10005 [(522,p 0x2141ac20d58e6a8c9894174c8314418834618830c2),(174,p 0x2141ac20d58e6a8c9894174c831439882c518828c2),(261,p 0x6b5a25291e318c1c318818c2),(1391,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step114210 : Forces 17 181 16 [1,3,0,14,12,0,0,9,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90628 : Forces 17 181 15 [1,3,0,14,12,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114205⟩, True.intro⟩, True.intro⟩, step114206⟩, step114207⟩, True.intro⟩, step114208⟩, True.intro⟩, True.intro⟩, step114209⟩, step114210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114211 : Forces 17 181 16 [1,3,0,0,12,14,0,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step114212 : Forces 17 181 16 [1,3,15,0,12,14,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144851 : Forces 17 181 17 [1,3,0,15,12,14,0,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c834618830c2),(4,p 0x2185062c6b1464b4a0b94730839439c834618830c2),(12,p 0x2184e62c6b1464b4a0a92730839439c834518828c2),(8,p 0x10b66316318a2e52504c839839ca24418820c2),(4,p 0xdb2631629292239cc1c318818c2),(2,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step144852 : Forces 17 181 17 [1,3,16,15,12,14,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step167464 : Forces 17 181 18 [1,3,0,15,12,14,16,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167465 : Forces 17 181 18 [1,3,17,15,12,14,16,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167466 : Forces 17 181 18 [1,3,0,15,12,14,16,9,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step167467 : Forces 17 181 18 [1,3,0,15,12,14,16,9,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167468 : Forces 17 181 18 [1,3,0,15,12,14,16,9,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 16 30 ?_
  decide +kernel

theorem step144853 : Forces 17 181 17 [1,3,0,15,12,14,16,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167466⟩, True.intro⟩, True.intro⟩, step167467⟩, step167468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144854 : Forces 17 181 17 [1,3,0,15,12,14,0,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step144855 : Forces 17 181 17 [1,3,0,15,12,14,0,9,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x10a0d6106ac7b5464c4a0b92730839441c834618830c2),(2000,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step144856 : Forces 17 181 17 [1,3,0,15,12,14,0,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114213 : Forces 17 181 16 [1,3,0,15,12,14,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144853⟩, True.intro⟩, step144854⟩, True.intro⟩, True.intro⟩, step144855⟩, step144856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144857 : Forces 17 181 17 [1,3,0,0,12,14,15,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step144858 : Forces 17 181 17 [1,3,16,0,12,14,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step167469 : Forces 17 181 18 [1,3,0,16,12,14,15,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167470 : Forces 17 181 18 [1,3,17,16,12,14,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167471 : Forces 17 181 18 [1,3,0,16,12,14,15,9,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167472 : Forces 17 181 18 [1,3,0,16,12,14,15,9,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167473 : Forces 17 181 18 [1,3,0,16,12,14,15,9,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step144859 : Forces 17 181 17 [1,3,0,16,12,14,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167471⟩, True.intro⟩, True.intro⟩, step167472⟩, step167473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144860 : Forces 17 181 17 [1,3,0,0,12,14,15,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step144861 : Forces 17 181 17 [1,3,0,0,12,14,15,9,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144862 : Forces 17 181 17 [1,3,0,0,12,14,15,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step114214 : Forces 17 181 16 [1,3,0,0,12,14,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144858⟩, step144859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144860⟩, True.intro⟩, True.intro⟩, step144861⟩, step144862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114215 : Forces 17 181 16 [1,3,0,0,12,14,0,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(492,p 0x2185062c7314318918c41728e612729134618830c2),(164,p 0x85b318b18c51320e60e728d24418820c2),(164,p 0x2164c62c88e730b24318818c2),(819,p 0x759318b10738b1c318818c2)] ?_
  decide +kernel

theorem step114216 : Forces 17 181 16 [1,3,0,0,12,14,0,9,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 10004 [(222,p 0x2141ac20d5906a8c98941728e612729134618830c2),(445,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(666,p 0x6b5a25290e73891c318818c2),(445,p 0x739c2108)] ?_
  decide +kernel

theorem step114217 : Forces 17 181 16 [1,3,0,0,12,14,0,9,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90629 : Forces 17 181 15 [1,3,0,0,12,14,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114212⟩, step114213⟩, True.intro⟩, True.intro⟩, step114214⟩, True.intro⟩, step114215⟩, True.intro⟩, True.intro⟩, step114216⟩, step114217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114218 : Forces 17 181 16 [1,3,0,0,12,0,14,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step114219 : Forces 17 181 16 [1,3,15,0,12,0,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144863 : Forces 17 181 17 [1,3,0,15,12,0,14,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144864 : Forces 17 181 17 [1,3,16,15,12,0,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167474 : Forces 17 181 18 [1,3,0,15,12,16,14,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167475 : Forces 17 181 18 [1,3,17,15,12,16,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167476 : Forces 17 181 18 [1,3,0,15,12,16,14,9,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step167477 : Forces 17 181 18 [1,3,0,15,12,16,14,9,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167478 : Forces 17 181 18 [1,3,0,15,12,16,14,9,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 16 30 ?_
  decide +kernel

theorem step144865 : Forces 17 181 17 [1,3,0,15,12,16,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167476⟩, True.intro⟩, True.intro⟩, step167477⟩, step167478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167479 : Forces 17 181 18 [1,3,0,15,12,0,14,9,16,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step167480 : Forces 17 181 18 [1,3,17,15,12,0,14,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 35 ?_
  decide +kernel

theorem step167481 : Forces 17 181 18 [1,3,0,15,12,17,14,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 11 43 ?_
  decide +kernel

theorem step167482 : Forces 17 181 18 [1,3,0,15,12,0,14,9,16,10,8,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step167483 : Forces 17 181 18 [1,3,0,15,12,0,14,9,16,10,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144866 : Forces 17 181 17 [1,3,0,15,12,0,14,9,16,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167480⟩, True.intro⟩, True.intro⟩, step167481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167482⟩, step167483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144867 : Forces 17 181 17 [1,3,0,15,12,0,14,9,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144868 : Forces 17 181 17 [1,3,0,15,12,0,14,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114220 : Forces 17 181 16 [1,3,0,15,12,0,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144864⟩, True.intro⟩, True.intro⟩, step144865⟩, True.intro⟩, True.intro⟩, step144866⟩, True.intro⟩, True.intro⟩, step144867⟩, step144868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144869 : Forces 17 181 17 [1,3,0,0,12,15,14,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step144870 : Forces 17 181 17 [1,3,16,0,12,15,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step167484 : Forces 17 181 18 [1,3,0,16,12,15,14,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167485 : Forces 17 181 18 [1,3,17,16,12,15,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167486 : Forces 17 181 18 [1,3,0,16,12,15,14,9,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step167487 : Forces 17 181 18 [1,3,0,16,12,15,14,9,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167488 : Forces 17 181 18 [1,3,0,16,12,15,14,9,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step144871 : Forces 17 181 17 [1,3,0,16,12,15,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167486⟩, True.intro⟩, True.intro⟩, step167487⟩, step167488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144872 : Forces 17 181 17 [1,3,0,0,12,15,14,9,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(139,p 0x2185062c8314358918c41134618830c2),(278,p 0x2185062c7314318918c41134618830c2),(416,p 0x85b318b18c50d24418820c2),(834,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step144873 : Forces 17 181 17 [1,3,0,0,12,15,14,9,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(1,p 0x1294891c318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step144874 : Forces 17 181 17 [1,3,0,0,12,15,14,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step114221 : Forces 17 181 16 [1,3,0,0,12,15,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144870⟩, step144871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144872⟩, True.intro⟩, True.intro⟩, step144873⟩, step144874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114222 : Forces 17 181 16 [1,3,0,0,12,0,14,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(243,p 0x2185062c8314318918c40c61cb92629134618830c2),(97,p 0x10c28316358a18c48c620990628f2c518828c2),(971,p 0x42d98c58c62888e628b24418820c2),(388,p 0x631818c61218c6)] ?_
  decide +kernel

theorem step114223 : Forces 17 181 16 [1,3,0,0,12,0,14,9,0,10,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114224 : Forces 17 181 16 [1,3,0,0,12,0,14,9,0,10,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90630 : Forces 17 181 15 [1,3,0,0,12,0,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114219⟩, step114220⟩, True.intro⟩, step114221⟩, True.intro⟩, True.intro⟩, step114222⟩, True.intro⟩, True.intro⟩, step114223⟩, step114224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90631 : Forces 17 181 15 [1,3,0,0,12,0,0,9,14,10,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(78,p 0x430a0c5906286b1231882ea92629134618830c2),(387,p 0x430a0c58e628631231882ea92629134618830c2),(233,p 0x859318b2278c628b24318818c2),(1162,p 0x759318b2268c628b1c318818c2),(466,p 0x739c2108)] ?_
  decide +kernel

theorem step90632 : Forces 17 181 15 [1,3,0,0,12,0,0,9,0,10,8,14,0,6,5,2] [] Required := by
  refine priced 10007 [(136,p 0x42835841ab20d51b312832a92629134618830c2),(216,p 0x42835841ab1cd51931282ea92629134618830c2),(82,p 0x42835841ab1cd51931282e990629134618830c2),(216,p 0x42835841ab1ad51931282e990628f34618830c2),(55,p 0x42835841ab1ad51931282e990628f2c518828c2),(569,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step90633 : Forces 17 181 15 [1,3,0,0,12,0,0,9,0,10,8,0,14,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x21418b20c51931282ea92629134618830c2),(371,p 0x21358b18c5172d282a890628d2c518828c2),(555,p 0x18c61525282278c628b1c318818c2),(185,p 0x18c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step71707 : Forces 17 181 14 [1,3,0,0,12,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90627⟩, step90628⟩, True.intro⟩, step90629⟩, step90630⟩, True.intro⟩, step90631⟩, True.intro⟩, True.intro⟩, step90632⟩, step90633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53687 : Forces 17 181 13 [1,3,0,0,12,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71707
  decide +kernel

theorem step90634 : Forces 17 181 15 [1,3,0,0,0,12,0,9,0,10,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step90635 : Forces 17 181 15 [1,3,14,0,0,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step90636 : Forces 17 181 15 [1,3,0,14,0,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(491,p 0x430a0c58e628c98941728e622414834618830c2),(388,p 0x42d98c58c628b94941320e61e314824418820c2),(180,p 0x42d98c58c628b94941120e61e314824418820c2),(52,p 0x42d98c58c628b94941120e61a294824418820c2),(26,p 0x1b64c62c4a52447398294a1c318818c2),(103,p 0x318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step114225 : Forces 17 181 16 [1,3,0,0,14,12,0,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step114226 : Forces 17 181 16 [1,3,15,0,14,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144875 : Forces 17 181 17 [1,3,0,15,14,12,0,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c834618830c2),(4,p 0x2185062c6b1464b4a0b94730839439c834618830c2),(12,p 0x2184e62c6b1464b4a0a92730839439c834518828c2),(8,p 0x10b66316318a2e52504c839839ca24418820c2),(4,p 0xdb2631629292239cc1c318818c2),(2,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step144876 : Forces 17 181 17 [1,3,16,15,14,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step167489 : Forces 17 181 18 [1,3,0,15,14,12,16,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167490 : Forces 17 181 18 [1,3,17,15,14,12,16,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167491 : Forces 17 181 18 [1,3,0,15,14,12,16,9,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167492 : Forces 17 181 18 [1,3,0,15,14,12,16,9,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167493 : Forces 17 181 18 [1,3,0,15,14,12,16,9,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step144877 : Forces 17 181 17 [1,3,0,15,14,12,16,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167491⟩, True.intro⟩, True.intro⟩, step167492⟩, step167493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144878 : Forces 17 181 17 [1,3,0,15,14,12,0,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step144879 : Forces 17 181 17 [1,3,0,15,14,12,0,9,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x10a0d6106ac7b5464c4a0b92730839441c834618830c2),(2000,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step144880 : Forces 17 181 17 [1,3,0,15,14,12,0,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114227 : Forces 17 181 16 [1,3,0,15,14,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144877⟩, True.intro⟩, step144878⟩, True.intro⟩, True.intro⟩, step144879⟩, step144880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144881 : Forces 17 181 17 [1,3,0,0,14,12,15,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step144882 : Forces 17 181 17 [1,3,16,0,14,12,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step167494 : Forces 17 181 18 [1,3,0,16,14,12,15,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167495 : Forces 17 181 18 [1,3,17,16,14,12,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step167496 : Forces 17 181 18 [1,3,0,16,14,12,15,9,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step167497 : Forces 17 181 18 [1,3,0,16,14,12,15,9,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167498 : Forces 17 181 18 [1,3,0,16,14,12,15,9,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144883 : Forces 17 181 17 [1,3,0,16,14,12,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167496⟩, True.intro⟩, True.intro⟩, step167497⟩, step167498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144884 : Forces 17 181 17 [1,3,0,0,14,12,15,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step144885 : Forces 17 181 17 [1,3,0,0,14,12,15,9,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144886 : Forces 17 181 17 [1,3,0,0,14,12,15,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step114228 : Forces 17 181 16 [1,3,0,0,14,12,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144882⟩, step144883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144884⟩, True.intro⟩, True.intro⟩, step144885⟩, step144886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114229 : Forces 17 181 16 [1,3,0,0,14,12,0,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(159,p 0x2185062c8314358918c41728e612729134618830c2),(317,p 0x2185062c7314318918c41728e612729134618830c2),(476,p 0x85b318b18c51320e60e728d24418820c2),(477,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step114230 : Forces 17 181 16 [1,3,0,0,14,12,0,9,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 10004 [(222,p 0x2141ac20d5906a8c98941728e612729134618830c2),(445,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(666,p 0x6b5a25290e73891c318818c2),(445,p 0x739c2108)] ?_
  decide +kernel

theorem step114231 : Forces 17 181 16 [1,3,0,0,14,12,0,9,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90637 : Forces 17 181 15 [1,3,0,0,14,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114226⟩, step114227⟩, True.intro⟩, True.intro⟩, step114228⟩, True.intro⟩, step114229⟩, True.intro⟩, True.intro⟩, step114230⟩, step114231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90638 : Forces 17 181 15 [1,3,0,0,0,12,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(445,p 0x216cc62c63145ca4a04a4e3cd24418820c2),(667,p 0x6cc6304a522c91c318818c2),(444,p 0x162108)] ?_
  decide +kernel

theorem step90639 : Forces 17 181 15 [1,3,0,0,0,12,0,9,14,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(25,p 0x430a0c5906286b1231882e59cc55134618830c2),(153,p 0x430a0c58f628631231882e59cc4d134618830c2),(305,p 0x430a0c58e628631231882e51cc44f34618830c2),(535,p 0x10b66316318a2641cc3cd24418820c2),(51,p 0x6d9318b2239cc3491c318818c2),(280,p 0x6cc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step90640 : Forces 17 181 15 [1,3,0,0,0,12,0,9,0,10,8,14,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1ed51931282e51cc44f34618830c2),(333,p 0x94a439ce2c91c318818c2),(1000,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step90641 : Forces 17 181 15 [1,3,0,0,0,12,0,9,0,10,8,0,14,6,5,2] [] Required := by
  refine priced 10004 [(76,p 0x21418b20c51d31282e59cc4d134618830c2),(303,p 0x21418b20c51b31282e51cc4cf34618830c2),(530,p 0xc98c59525282239cc3491c318818c2),(758,p 0x32631629292239cc3491c318818c2),(530,p 0x18c60a4a441ce3491c318818c2)] ?_
  decide +kernel

theorem step71708 : Forces 17 181 14 [1,3,0,0,0,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90635⟩, step90636⟩, step90637⟩, True.intro⟩, step90638⟩, True.intro⟩, step90639⟩, True.intro⟩, True.intro⟩, step90640⟩, step90641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53688 : Forces 17 181 13 [1,3,0,0,0,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71708
  decide +kernel

theorem step90642 : Forces 17 181 15 [1,3,0,0,0,0,12,9,0,10,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90643 : Forces 17 181 15 [1,3,14,0,0,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step114232 : Forces 17 181 16 [1,3,0,14,0,0,12,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step114233 : Forces 17 181 16 [1,3,15,14,0,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144887 : Forces 17 181 17 [1,3,0,14,15,0,12,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144888 : Forces 17 181 17 [1,3,16,14,15,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167499 : Forces 17 181 18 [1,3,0,14,15,16,12,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167500 : Forces 17 181 18 [1,3,17,14,15,16,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167501 : Forces 17 181 18 [1,3,0,14,15,16,12,9,17,10,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(465,p 0x861418b1cc50c624631034618830c2),(698,p 0x216cc62c631424418820c2),(232,p 0xc63018c6)] ?_
  decide +kernel

theorem step167502 : Forces 17 181 18 [1,3,0,14,15,16,12,9,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167503 : Forces 17 181 18 [1,3,0,14,15,16,12,9,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step144889 : Forces 17 181 17 [1,3,0,14,15,16,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167501⟩, True.intro⟩, True.intro⟩, step167502⟩, step167503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144890 : Forces 17 181 17 [1,3,0,14,15,0,12,9,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step144891 : Forces 17 181 17 [1,3,0,14,15,0,12,9,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144892 : Forces 17 181 17 [1,3,0,14,15,0,12,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114234 : Forces 17 181 16 [1,3,0,14,15,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144888⟩, True.intro⟩, True.intro⟩, step144889⟩, True.intro⟩, True.intro⟩, step144890⟩, True.intro⟩, True.intro⟩, step144891⟩, step144892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114235 : Forces 17 181 16 [1,3,0,14,0,15,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(408,p 0x2185062c831464c4a05a4e292626414834618830c2),(612,p 0x10b66316318a2e525025271e294824418820c2),(409,p 0xd98c6094a4294a1c318818c2),(204,p 0x318c12948529418c6)] ?_
  decide +kernel

theorem step114236 : Forces 17 181 16 [1,3,0,14,0,0,12,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c6249a239482c518828c2),(417,p 0x42c98c58c62889a294824418820c2),(417,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114237 : Forces 17 181 16 [1,3,0,14,0,0,12,9,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940b49c9a2394834518828c2),(370,p 0x6b5a25291e294a1c318818c2),(1482,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step114238 : Forces 17 181 16 [1,3,0,14,0,0,12,9,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step90644 : Forces 17 181 15 [1,3,0,14,0,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114233⟩, True.intro⟩, step114234⟩, step114235⟩, True.intro⟩, True.intro⟩, step114236⟩, True.intro⟩, True.intro⟩, step114237⟩, step114238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114239 : Forces 17 181 16 [1,3,0,0,14,0,12,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step114240 : Forces 17 181 16 [1,3,15,0,14,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144893 : Forces 17 181 17 [1,3,0,15,14,0,12,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144894 : Forces 17 181 17 [1,3,16,15,14,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167504 : Forces 17 181 18 [1,3,0,15,14,16,12,9,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167505 : Forces 17 181 18 [1,3,17,15,14,16,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167506 : Forces 17 181 18 [1,3,0,15,14,16,12,9,17,10,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(465,p 0x861418b1cc50c624631034618830c2),(698,p 0x216cc62c631424418820c2),(232,p 0xc63018c6)] ?_
  decide +kernel

theorem step167507 : Forces 17 181 18 [1,3,0,15,14,16,12,9,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167508 : Forces 17 181 18 [1,3,0,15,14,16,12,9,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144895 : Forces 17 181 17 [1,3,0,15,14,16,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167506⟩, True.intro⟩, True.intro⟩, step167507⟩, step167508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144896 : Forces 17 181 17 [1,3,0,15,14,0,12,9,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step144897 : Forces 17 181 17 [1,3,0,15,14,0,12,9,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144898 : Forces 17 181 17 [1,3,0,15,14,0,12,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114241 : Forces 17 181 16 [1,3,0,15,14,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144894⟩, True.intro⟩, True.intro⟩, step144895⟩, True.intro⟩, True.intro⟩, step144896⟩, True.intro⟩, True.intro⟩, step144897⟩, step144898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114242 : Forces 17 181 16 [1,3,0,0,14,15,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(155,p 0x2185062c831464c4a05a4e2d2612929134618830c2),(155,p 0x2185062c831464c4a05a4e292612929134618830c2),(155,p 0x2185062c731464c4a05a4e292612929134618830c2),(465,p 0x85b318b18c517292812938b24418820c2),(543,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step114243 : Forces 17 181 16 [1,3,0,0,14,0,12,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(243,p 0x2185062c8314318918c40c61cb92629134618830c2),(97,p 0x10c28316358a18c48c620990628f2c518828c2),(971,p 0x42d98c58c62888e628b24418820c2),(388,p 0x631818c61218c6)] ?_
  decide +kernel

theorem step114244 : Forces 17 181 16 [1,3,0,0,14,0,12,9,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d58e6a8c98940b49c990628f2c518828c2),(5,p 0x6b5a25290c63091c318818c2),(4,p 0x94a42108)] ?_
  decide +kernel

theorem step114245 : Forces 17 181 16 [1,3,0,0,14,0,12,9,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step90645 : Forces 17 181 15 [1,3,0,0,14,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114240⟩, step114241⟩, True.intro⟩, step114242⟩, True.intro⟩, True.intro⟩, step114243⟩, True.intro⟩, True.intro⟩, step114244⟩, step114245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90646 : Forces 17 181 15 [1,3,0,0,0,14,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(445,p 0x216cc62c63145ca4a04a4e3cd24418820c2),(667,p 0x6cc6304a522c91c318818c2),(444,p 0x162108)] ?_
  decide +kernel

theorem step90647 : Forces 17 181 15 [1,3,0,0,0,0,12,9,14,10,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step90648 : Forces 17 181 15 [1,3,0,0,0,0,12,9,0,10,8,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816939544f2c518828c2),(666,p 0x35ad12948d2c91c318818c2),(667,p 0x12948d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step90649 : Forces 17 181 15 [1,3,0,0,0,0,12,9,0,10,8,0,14,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x21418b20c51931281693954512c518828c2),(1482,p 0x64c62ca92940f34b1c318818c2),(741,p 0x318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71709 : Forces 17 181 14 [1,3,0,0,0,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90643⟩, step90644⟩, step90645⟩, step90646⟩, True.intro⟩, True.intro⟩, step90647⟩, True.intro⟩, True.intro⟩, step90648⟩, step90649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53689 : Forces 17 181 13 [1,3,0,0,0,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71709
  decide +kernel

theorem step53690 : Forces 17 181 13 [1,3,0,0,0,0,0,9,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(55,p 0x861418b1cc50c62463105d54cf34618830c2),(438,p 0x861418b1ac50c62463105d54cf34618830c2),(55,p 0x861418b1ac50c62463105d344d34518828c2),(438,p 0x216cc62c63144d13cb24418820c2),(110,p 0x216cc62c631444f34b24418820c2),(82,p 0x3663183cd2c91c318818c2)] ?_
  decide +kernel

theorem step53691 : Forces 17 181 13 [1,3,0,0,0,0,0,9,0,10,8,12,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x8506b0835641aa3262505d545134618830c2),(555,p 0xd6b44a5244d2c91c318818c2),(556,p 0xd6b44a523cd2c91c318818c2),(1111,p 0x1e6962108)] ?_
  decide +kernel

theorem step53692 : Forces 17 181 13 [1,3,0,0,0,0,0,9,0,10,8,0,12,6,5,2] [] Required := by
  refine collision 9 11 12 14 18 ?_
  decide +kernel

theorem step12041 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,8,10,0,6,5,2] [] Required := by
  refine priced 10000 [(65,p 0x10a0d6106aceb262505d54d134618830c2),(64,p 0x10a0d6106aceb262505d545134618830c2),(356,p 0x10a0d6106acdb262505d545134618830c2),(65,p 0x10a0d6106acdb262505d544f34618830c2),(130,p 0x10a0d6106acdb262505d344f2c518828c2),(32,p 0x10a0d6106accb25a5055344f2c518828c2),(32,p 0x84d6b0cae52504d134b24418820c2),(97,p 0xd6b4ba64a5044f2c91c318818c2),(33,p 0xd6b4aa64a5044f2c91c318818c2),(97,p 0x35ad2a4a5244d2c91c318818c2),(259,p 0x35ad2a4a523cd2c91c318818c2),(97,p 0x2a4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step12042 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,8,0,10,6,5,2] [] Required := by
  refine priced 10000 [(305,p 0x85062cdb25a505d544f34618830c2),(382,p 0x84e62cdb25a5055344f34518828c2),(229,p 0x74d62cbae52504d13cb24418820c2),(76,p 0x6cc62cbae52504cf34b1c318818c2),(77,p 0x6cc62cbaa4a5044f34b1c318818c2),(152,p 0xc630ba64a5044f3491c318818c2),(77,p 0xc630ba64a5044d3491c318818c2)] ?_
  decide +kernel

end Pure17L181
