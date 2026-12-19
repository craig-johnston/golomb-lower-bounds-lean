import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4266 : Forces 13 101 7 [1,2,0,0,0,0,0,0,5,0,4,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994d344f2c518828c2),(1,p 0x64c62cc98a4934d13cd24418820c2),(1,p 0x19318b18a51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4267 : Forces 13 101 7 [1,2,6,0,0,0,0,0,5,0,4,0] [] Required := by
  refine priced 9998 [(444,p 0x32631664c524ca689e68c41862083102),(223,p 0x32631664c524aa689e68841842082102),(444,p 0x32631664c524aa689e58841842082102),(222,p 0x32631664c5249a689e58841842082102),(1334,p 0x19318b2279a294a)] ?_
  decide +kernel

theorem step4268 : Forces 13 101 7 [1,2,0,6,0,0,0,0,5,0,4,0] [] Required := by
  refine priced 10000 [(667,p 0x32631664c524ca69a239482c518828c2),(666,p 0x32631664c5249a689e314824418820c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step4269 : Forces 13 101 7 [1,2,0,0,6,0,0,0,5,0,4,0] [] Required := by
  refine priced 10001 [(417,p 0x32631664c524cae992628f34618830c2),(208,p 0x32631664c524ba6990628d2c518828c2),(208,p 0x32631664c524ba688e628d2c518828c2),(417,p 0x32631664b5249a278e628b1c318818c2),(417,p 0xc63039ce)] ?_
  decide +kernel

theorem step4270 : Forces 13 101 7 [1,2,0,0,0,6,0,0,5,0,4,0] [] Required := by
  refine priced 9997 [(222,p 0x32631664c524cae59cc4cf34618830c2),(222,p 0x32631664c524caa49cc4cf34618830c2),(223,p 0x32631664c524aa641cc3cd24418820c2),(444,p 0x32631664c5249a641cc3cd24418820c2),(222,p 0x3263165ca52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step4271 : Forces 13 101 7 [1,2,0,0,0,0,6,0,5,0,4,0] [] Required := by
  refine priced 10001 [(286,p 0x32631664c524b9483934cf34518828c2),(285,p 0x32631664c524b94839344f2c518828c2),(286,p 0x32631664c52499283913cd24418820c2),(286,p 0x32631664c52499283913cb24418820c2),(286,p 0x32631664b524992838f3cb24318818c2)] ?_
  decide +kernel

theorem step4272 : Forces 13 101 7 [1,2,0,0,0,0,0,6,5,0,4,0] [] Required := by
  refine priced 10000 [(185,p 0x32631664c524629055344f2c518828c2),(741,p 0x32631664c52462904d344f2c518828c2),(185,p 0x32631664c5245a904d344924418820c2)] ?_
  decide +kernel

theorem step4273 : Forces 13 101 7 [1,2,0,0,0,0,0,0,5,6,4,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994d344f2c518828c2),(1,p 0x326316318a18c4934d13cd24418820c2),(1,p 0x19318b18c51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step10605 : Forces 13 101 8 [1,2,0,0,0,0,0,0,5,0,4,6] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step10606 : Forces 13 101 8 [1,2,7,0,0,0,0,0,5,0,4,6] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step10607 : Forces 13 101 8 [1,2,0,7,0,0,0,0,5,0,4,6] [] Required := by
  refine priced 16 [(1,p 0x64c524ba699e39482c518828c2),(1,p 0x64c524ba699e39482c418820c2)] ?_
  decide +kernel

theorem step22753 : Forces 13 101 9 [1,2,0,0,7,0,0,0,5,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22754 : Forces 13 101 9 [1,2,8,0,7,0,0,0,5,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22755 : Forces 13 101 9 [1,2,0,8,7,0,0,0,5,0,4,6] [] Required := by
  refine priced 9999 [(370,p 0x3262926554c831439882c518828c2),(741,p 0x3262925d34c731439882c518828c2),(370,p 0x294a1e318c)] ?_
  decide +kernel

theorem step51197 : Forces 13 101 10 [1,2,0,0,7,8,0,0,5,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step51198 : Forces 13 101 10 [1,2,9,0,7,8,0,0,5,0,4,6] [] Required := by
  refine priced 10001 [(455,p 0x19314932a92730839478c41862083102),(454,p 0x1931492e990730739468a41852082902),(1818,p 0x294a2239ce)] ?_
  decide +kernel

theorem step51199 : Forces 13 101 10 [1,2,0,9,7,8,0,0,5,0,4,6] [] Required := by
  refine priced 10000 [(741,p 0x19314932992730839439c82c518828c2),(370,p 0x1931492e990730739439c82c518828c2),(370,p 0xa52839ce)] ?_
  decide +kernel

theorem step166483 : Forces 13 101 12 [1,2,0,0,7,8,9,0,5,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step253543 : Forces 13 101 13 [1,2,11,0,7,8,9,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step253544 : Forces 13 101 13 [1,2,11,12,7,8,9,0,5,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step253545 : Forces 13 101 13 [1,2,11,0,7,8,9,12,5,0,4,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step253546 : Forces 13 101 13 [1,2,11,0,7,8,9,0,5,12,4,6] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step166484 : Forces 13 101 12 [1,2,11,0,7,8,9,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step253544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253545⟩, True.intro⟩, step253546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253547 : Forces 13 101 13 [1,2,0,11,7,8,9,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253548 : Forces 13 101 13 [1,2,12,11,7,8,9,0,5,0,4,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step253549 : Forces 13 101 13 [1,2,0,11,7,8,9,12,5,0,4,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step253550 : Forces 13 101 13 [1,2,0,11,7,8,9,0,5,12,4,6] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step166485 : Forces 13 101 12 [1,2,0,11,7,8,9,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253549⟩, True.intro⟩, step253550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166486 : Forces 13 101 12 [1,2,0,0,7,8,9,11,5,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38f2c518828c2)] ?_
  decide +kernel

theorem step166487 : Forces 13 101 12 [1,2,0,0,7,8,9,0,5,11,4,6] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101401 : Forces 13 101 11 [1,2,0,0,7,8,9,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step166483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166484⟩, step166485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166486⟩, True.intro⟩, step166487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51200 : Forces 13 101 10 [1,2,0,0,7,8,9,0,5,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101401
  decide +kernel

theorem step51201 : Forces 13 101 10 [1,2,0,0,7,8,0,9,5,0,4,6] [] Required := by
  refine priced 9997 [(317,p 0x19314918a41724e612728f34618830c2),(477,p 0x19314918a41524e612728d2c518828c2),(158,p 0x19314918a41324e610728d2c518828c2),(159,p 0x2d4a0e73891c318818c2)] ?_
  decide +kernel

theorem step51202 : Forces 13 101 10 [1,2,0,0,7,8,0,0,5,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step22756 : Forces 13 101 9 [1,2,0,0,7,8,0,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step51197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51198⟩, step51199⟩, True.intro⟩, True.intro⟩, step51200⟩, step51201⟩, True.intro⟩, step51202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51203 : Forces 13 101 10 [1,2,0,0,7,0,8,0,5,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51204 : Forces 13 101 10 [1,2,9,0,7,0,8,0,5,0,4,6] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step51205 : Forces 13 101 10 [1,2,0,9,7,0,8,0,5,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step166488 : Forces 13 101 12 [1,2,0,0,7,9,8,0,5,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step253551 : Forces 13 101 13 [1,2,11,0,7,9,8,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step253552 : Forces 13 101 13 [1,2,11,12,7,9,8,0,5,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step253553 : Forces 13 101 13 [1,2,11,0,7,9,8,12,5,0,4,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step253554 : Forces 13 101 13 [1,2,11,0,7,9,8,0,5,12,4,6] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166489 : Forces 13 101 12 [1,2,11,0,7,9,8,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step253552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253553⟩, True.intro⟩, step253554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253555 : Forces 13 101 13 [1,2,0,11,7,9,8,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253556 : Forces 13 101 13 [1,2,12,11,7,9,8,0,5,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step253557 : Forces 13 101 13 [1,2,0,11,7,9,8,12,5,0,4,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step253558 : Forces 13 101 13 [1,2,0,11,7,9,8,0,5,12,4,6] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166490 : Forces 13 101 12 [1,2,0,11,7,9,8,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253557⟩, True.intro⟩, step253558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166491 : Forces 13 101 12 [1,2,0,0,7,9,8,11,5,0,4,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step166492 : Forces 13 101 12 [1,2,0,0,7,9,8,0,5,11,4,6] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step101402 : Forces 13 101 11 [1,2,0,0,7,9,8,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step166488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166489⟩, step166490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166491⟩, True.intro⟩, step166492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51206 : Forces 13 101 10 [1,2,0,0,7,9,8,0,5,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101402
  decide +kernel

theorem step51207 : Forces 13 101 10 [1,2,0,0,7,0,8,9,5,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step51208 : Forces 13 101 10 [1,2,0,0,7,0,8,0,5,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22757 : Forces 13 101 9 [1,2,0,0,7,0,8,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step51203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51204⟩, step51205⟩, True.intro⟩, step51206⟩, True.intro⟩, step51207⟩, True.intro⟩, step51208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22758 : Forces 13 101 9 [1,2,0,0,7,0,0,8,5,0,4,6] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a992628f34618830c2),(451,p 0x32629231482a992628d2c518828c2),(270,p 0x32629231482a990628d2c518828c2),(90,p 0xa52879a318a1c318818c2)] ?_
  decide +kernel

theorem step22759 : Forces 13 101 9 [1,2,0,0,7,0,0,0,5,8,4,6] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10608 : Forces 13 101 8 [1,2,0,0,7,0,0,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step22753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22754⟩, step22755⟩, True.intro⟩, step22756⟩, step22757⟩, step22758⟩, True.intro⟩, step22759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22760 : Forces 13 101 9 [1,2,0,0,0,7,0,0,5,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22761 : Forces 13 101 9 [1,2,8,0,0,7,0,0,5,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22762 : Forces 13 101 9 [1,2,0,8,0,7,0,0,5,0,4,6] [] Required := by
  refine priced 16 [(1,p 0x3262925d324e61e39482c518828c2),(1,p 0x3262925d324e61e39482c418820c2)] ?_
  decide +kernel

theorem step51209 : Forces 13 101 10 [1,2,0,0,8,7,0,0,5,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step51210 : Forces 13 101 10 [1,2,9,0,8,7,0,0,5,0,4,6] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step166493 : Forces 13 101 12 [1,2,0,9,8,7,0,0,5,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step166494 : Forces 13 101 12 [1,2,11,9,8,7,0,0,5,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step253559 : Forces 13 101 13 [1,2,0,9,8,7,11,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253560 : Forces 13 101 13 [1,2,12,9,8,7,11,0,5,0,4,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step253561 : Forces 13 101 13 [1,2,0,9,8,7,11,12,5,0,4,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step253562 : Forces 13 101 13 [1,2,0,9,8,7,11,0,5,12,4,6] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step166495 : Forces 13 101 12 [1,2,0,9,8,7,11,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253561⟩, True.intro⟩, step253562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166496 : Forces 13 101 12 [1,2,0,9,8,7,0,11,5,0,4,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step166497 : Forces 13 101 12 [1,2,0,9,8,7,0,0,5,11,4,6] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101403 : Forces 13 101 11 [1,2,0,9,8,7,0,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step166493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166495⟩, step166496⟩, True.intro⟩, step166497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51211 : Forces 13 101 10 [1,2,0,9,8,7,0,0,5,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101403
  decide +kernel

theorem step166498 : Forces 13 101 12 [1,2,0,0,8,7,9,0,5,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step253563 : Forces 13 101 13 [1,2,11,0,8,7,9,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step253564 : Forces 13 101 13 [1,2,11,12,8,7,9,0,5,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step253565 : Forces 13 101 13 [1,2,11,0,8,7,9,12,5,0,4,6] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step253566 : Forces 13 101 13 [1,2,11,0,8,7,9,0,5,12,4,6] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step166499 : Forces 13 101 12 [1,2,11,0,8,7,9,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step253564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253565⟩, True.intro⟩, step253566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253567 : Forces 13 101 13 [1,2,0,11,8,7,9,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253568 : Forces 13 101 13 [1,2,12,11,8,7,9,0,5,0,4,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step253569 : Forces 13 101 13 [1,2,0,11,8,7,9,12,5,0,4,6] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step253570 : Forces 13 101 13 [1,2,0,11,8,7,9,0,5,12,4,6] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step166500 : Forces 13 101 12 [1,2,0,11,8,7,9,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253569⟩, True.intro⟩, step253570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166501 : Forces 13 101 12 [1,2,0,0,8,7,9,11,5,0,4,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step166502 : Forces 13 101 12 [1,2,0,0,8,7,9,0,5,11,4,6] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101404 : Forces 13 101 11 [1,2,0,0,8,7,9,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step166498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166499⟩, step166500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166501⟩, True.intro⟩, step166502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51212 : Forces 13 101 10 [1,2,0,0,8,7,9,0,5,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101404
  decide +kernel

theorem step51213 : Forces 13 101 10 [1,2,0,0,8,7,0,9,5,0,4,6] [] Required := by
  refine priced 9997 [(317,p 0x19314918a41724e612728f34618830c2),(477,p 0x19314918a41524e612728d2c518828c2),(158,p 0x19314918a41324e610728d2c518828c2),(159,p 0x2d4a0e73891c318818c2)] ?_
  decide +kernel

theorem step51214 : Forces 13 101 10 [1,2,0,0,8,7,0,0,5,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step22763 : Forces 13 101 9 [1,2,0,0,8,7,0,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step51209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51210⟩, step51211⟩, True.intro⟩, True.intro⟩, step51212⟩, step51213⟩, True.intro⟩, step51214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51215 : Forces 13 101 10 [1,2,0,0,0,7,8,0,5,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step51216 : Forces 13 101 10 [1,2,9,0,0,7,8,0,5,0,4,6] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(714,p 0x16a51321071a2108),(714,p 0x21081a2108)] ?_
  decide +kernel

theorem step51217 : Forces 13 101 10 [1,2,0,9,0,7,8,0,5,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step166503 : Forces 13 101 12 [1,2,0,0,9,7,8,0,5,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step253571 : Forces 13 101 13 [1,2,11,0,9,7,8,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step253572 : Forces 13 101 13 [1,2,11,12,9,7,8,0,5,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step253573 : Forces 13 101 13 [1,2,11,0,9,7,8,12,5,0,4,6] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step253574 : Forces 13 101 13 [1,2,11,0,9,7,8,0,5,12,4,6] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166504 : Forces 13 101 12 [1,2,11,0,9,7,8,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step253572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253573⟩, True.intro⟩, step253574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253575 : Forces 13 101 13 [1,2,0,11,9,7,8,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253576 : Forces 13 101 13 [1,2,12,11,9,7,8,0,5,0,4,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step253577 : Forces 13 101 13 [1,2,0,11,9,7,8,12,5,0,4,6] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step253578 : Forces 13 101 13 [1,2,0,11,9,7,8,0,5,12,4,6] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166505 : Forces 13 101 12 [1,2,0,11,9,7,8,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253577⟩, True.intro⟩, step253578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166506 : Forces 13 101 12 [1,2,0,0,9,7,8,11,5,0,4,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step166507 : Forces 13 101 12 [1,2,0,0,9,7,8,0,5,11,4,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101405 : Forces 13 101 11 [1,2,0,0,9,7,8,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step166503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166504⟩, step166505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166506⟩, True.intro⟩, step166507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51218 : Forces 13 101 10 [1,2,0,0,9,7,8,0,5,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101405
  decide +kernel

theorem step51219 : Forces 13 101 10 [1,2,0,0,0,7,8,9,5,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step51220 : Forces 13 101 10 [1,2,0,0,0,7,8,0,5,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step22764 : Forces 13 101 9 [1,2,0,0,0,7,8,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step51215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51216⟩, step51217⟩, step51218⟩, True.intro⟩, True.intro⟩, step51219⟩, True.intro⟩, step51220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22765 : Forces 13 101 9 [1,2,0,0,0,7,0,8,5,0,4,6] [] Required := by
  refine priced 33 [(1,p 0x32629231482a49cc4cd2c518828c2),(2,p 0x3262922d482649cc44d2c518828c2),(1,p 0x32629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step22766 : Forces 13 101 9 [1,2,0,0,0,7,0,0,5,8,4,6] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10609 : Forces 13 101 8 [1,2,0,0,0,7,0,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step22760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22761⟩, step22762⟩, step22763⟩, True.intro⟩, step22764⟩, step22765⟩, True.intro⟩, step22766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22767 : Forces 13 101 9 [1,2,0,0,0,0,7,0,5,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22768 : Forces 13 101 9 [1,2,8,0,0,0,7,0,5,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22769 : Forces 13 101 9 [1,2,0,8,0,0,7,0,5,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x3262925ca41c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step51221 : Forces 13 101 10 [1,2,0,0,8,0,7,0,5,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51222 : Forces 13 101 10 [1,2,9,0,8,0,7,0,5,0,4,6] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step51223 : Forces 13 101 10 [1,2,0,9,8,0,7,0,5,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step166508 : Forces 13 101 12 [1,2,0,0,8,9,7,0,5,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step253579 : Forces 13 101 13 [1,2,11,0,8,9,7,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step253580 : Forces 13 101 13 [1,2,11,12,8,9,7,0,5,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step253581 : Forces 13 101 13 [1,2,11,0,8,9,7,12,5,0,4,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step253582 : Forces 13 101 13 [1,2,11,0,8,9,7,0,5,12,4,6] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step166509 : Forces 13 101 12 [1,2,11,0,8,9,7,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step253580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253581⟩, True.intro⟩, step253582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253583 : Forces 13 101 13 [1,2,0,11,8,9,7,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253584 : Forces 13 101 13 [1,2,12,11,8,9,7,0,5,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step253585 : Forces 13 101 13 [1,2,0,11,8,9,7,12,5,0,4,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step253586 : Forces 13 101 13 [1,2,0,11,8,9,7,0,5,12,4,6] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step166510 : Forces 13 101 12 [1,2,0,11,8,9,7,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253585⟩, True.intro⟩, step253586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166511 : Forces 13 101 12 [1,2,0,0,8,9,7,11,5,0,4,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step166512 : Forces 13 101 12 [1,2,0,0,8,9,7,0,5,11,4,6] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step101406 : Forces 13 101 11 [1,2,0,0,8,9,7,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step166508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166509⟩, step166510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166511⟩, True.intro⟩, step166512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51224 : Forces 13 101 10 [1,2,0,0,8,9,7,0,5,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101406
  decide +kernel

theorem step51225 : Forces 13 101 10 [1,2,0,0,8,0,7,9,5,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step51226 : Forces 13 101 10 [1,2,0,0,8,0,7,0,5,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22770 : Forces 13 101 9 [1,2,0,0,8,0,7,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step51221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51222⟩, step51223⟩, True.intro⟩, step51224⟩, True.intro⟩, step51225⟩, True.intro⟩, step51226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51227 : Forces 13 101 10 [1,2,0,0,0,8,7,0,5,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step51228 : Forces 13 101 10 [1,2,9,0,0,8,7,0,5,0,4,6] [] Required := by
  refine priced 11 [(1,p 0x193149264a0e25061e68841842082102),(1,p 0x192d49264a0e21061e58841842082102),(2,p 0x294a)] ?_
  decide +kernel

theorem step51229 : Forces 13 101 10 [1,2,0,9,0,8,7,0,5,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step166513 : Forces 13 101 12 [1,2,0,0,9,8,7,0,5,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step253587 : Forces 13 101 13 [1,2,11,0,9,8,7,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step253588 : Forces 13 101 13 [1,2,11,12,9,8,7,0,5,0,4,6] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step253589 : Forces 13 101 13 [1,2,11,0,9,8,7,12,5,0,4,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step253590 : Forces 13 101 13 [1,2,11,0,9,8,7,0,5,12,4,6] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step166514 : Forces 13 101 12 [1,2,11,0,9,8,7,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step253588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253589⟩, True.intro⟩, step253590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253591 : Forces 13 101 13 [1,2,0,11,9,8,7,0,5,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253592 : Forces 13 101 13 [1,2,12,11,9,8,7,0,5,0,4,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step253593 : Forces 13 101 13 [1,2,0,11,9,8,7,12,5,0,4,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step253594 : Forces 13 101 13 [1,2,0,11,9,8,7,0,5,12,4,6] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step166515 : Forces 13 101 12 [1,2,0,11,9,8,7,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step253591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253593⟩, True.intro⟩, step253594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166516 : Forces 13 101 12 [1,2,0,0,9,8,7,11,5,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38f2c518828c2)] ?_
  decide +kernel

theorem step166517 : Forces 13 101 12 [1,2,0,0,9,8,7,0,5,11,4,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101407 : Forces 13 101 11 [1,2,0,0,9,8,7,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step166513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166514⟩, step166515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166516⟩, True.intro⟩, step166517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51230 : Forces 13 101 10 [1,2,0,0,9,8,7,0,5,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101407
  decide +kernel

theorem step51231 : Forces 13 101 10 [1,2,0,0,0,8,7,9,5,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step51232 : Forces 13 101 10 [1,2,0,0,0,8,7,0,5,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step22771 : Forces 13 101 9 [1,2,0,0,0,8,7,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step51227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51228⟩, step51229⟩, step51230⟩, True.intro⟩, True.intro⟩, step51231⟩, True.intro⟩, step51232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22772 : Forces 13 101 9 [1,2,0,0,0,0,7,8,5,0,4,6] [] Required := by
  refine priced 9999 [(625,p 0x326292314816a3934d12c518828c2),(208,p 0x326292314816a3933cd2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step22773 : Forces 13 101 9 [1,2,0,0,0,0,7,0,5,8,4,6] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10610 : Forces 13 101 8 [1,2,0,0,0,0,7,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step22767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22768⟩, step22769⟩, step22770⟩, step22771⟩, True.intro⟩, step22772⟩, True.intro⟩, step22773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10611 : Forces 13 101 8 [1,2,0,0,0,0,0,7,5,0,4,6] [] Required := by
  refine priced 9999 [(123,p 0x64c52462906554d134618830c2),(741,p 0x64c52462904d344d2c518828c2),(124,p 0x64c5245a904d344d24418820c2),(123,p 0x64b52452904d33cd24418820c2),(124,p 0x44f2c91c318818c2)] ?_
  decide +kernel

theorem step10612 : Forces 13 101 8 [1,2,0,0,0,0,0,0,5,7,4,6] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step4274 : Forces 13 101 7 [1,2,0,0,0,0,0,0,5,0,4,6] [] Required := by
  refine splitGap ?_ step10605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10606⟩, step10607⟩, step10608⟩, step10609⟩, step10610⟩, step10611⟩, True.intro⟩, step10612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1499 : Forces 13 101 6 [1,2,0,0,0,0,0,0,5,0,4,0] [] Required := by
  refine splitGap ?_ step4266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4267⟩, step4268⟩, step4269⟩, step4270⟩, step4271⟩, step4272⟩, True.intro⟩, step4273⟩, True.intro⟩, step4274⟩
  decide +kernel

end Pure13L101
