import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119513 : Forces 13 101 11 [1,6,0,0,4,8,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step190196 : Forces 13 101 12 [1,6,10,0,4,8,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step190197 : Forces 13 101 12 [1,6,10,11,4,8,0,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step362412 : Forces 13 101 14 [1,6,10,0,4,8,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362413 : Forces 13 101 14 [1,6,10,13,4,8,11,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step410814 : Forces 13 101 15 [1,6,10,0,4,8,11,13,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410815 : Forces 13 101 15 [1,6,10,14,4,8,11,13,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step410816 : Forces 13 101 15 [1,6,10,0,4,8,11,13,9,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362414 : Forces 13 101 14 [1,6,10,0,4,8,11,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step410814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362415 : Forces 13 101 14 [1,6,10,0,4,8,11,0,9,13,2,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] ?_
  decide +kernel

theorem step277875 : Forces 13 101 13 [1,6,10,0,4,8,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step362412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362414⟩, True.intro⟩, step362415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190198 : Forces 13 101 12 [1,6,10,0,4,8,11,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277875
  decide +kernel

theorem step362416 : Forces 13 101 14 [1,6,10,0,4,8,0,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362417 : Forces 13 101 14 [1,6,10,13,4,8,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step410817 : Forces 13 101 15 [1,6,10,0,4,8,13,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410818 : Forces 13 101 15 [1,6,10,14,4,8,13,11,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step410819 : Forces 13 101 15 [1,6,10,0,4,8,13,11,9,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step362418 : Forces 13 101 14 [1,6,10,0,4,8,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step410817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410820 : Forces 13 101 15 [1,6,10,0,4,8,0,11,9,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step410821 : Forces 13 101 15 [1,6,10,14,4,8,0,11,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step410822 : Forces 13 101 15 [1,6,10,0,4,8,14,11,9,13,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step362419 : Forces 13 101 14 [1,6,10,0,4,8,0,11,9,13,2,3] [] Required := by
  refine splitGap ?_ step410820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410821⟩, True.intro⟩, True.intro⟩, step410822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277876 : Forces 13 101 13 [1,6,10,0,4,8,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step362416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362417⟩, True.intro⟩, True.intro⟩, step362418⟩, True.intro⟩, True.intro⟩, step362419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190199 : Forces 13 101 12 [1,6,10,0,4,8,0,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277876
  decide +kernel

theorem step190200 : Forces 13 101 12 [1,6,10,0,4,8,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119514 : Forces 13 101 11 [1,6,10,0,4,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190197⟩, True.intro⟩, True.intro⟩, step190198⟩, step190199⟩, True.intro⟩, step190200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190201 : Forces 13 101 12 [1,6,0,10,4,8,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step190202 : Forces 13 101 12 [1,6,11,10,4,8,0,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step362420 : Forces 13 101 14 [1,6,0,10,4,8,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362421 : Forces 13 101 14 [1,6,13,10,4,8,11,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step362422 : Forces 13 101 14 [1,6,0,10,4,8,11,13,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step362423 : Forces 13 101 14 [1,6,0,10,4,8,11,0,9,13,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step277877 : Forces 13 101 13 [1,6,0,10,4,8,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step362420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362422⟩, True.intro⟩, step362423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190203 : Forces 13 101 12 [1,6,0,10,4,8,11,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277877
  decide +kernel

theorem step362424 : Forces 13 101 14 [1,6,0,10,4,8,0,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362425 : Forces 13 101 14 [1,6,13,10,4,8,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step435241 : Forces 13 101 16 [1,6,0,10,4,8,13,11,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435242 : Forces 13 101 16 [1,6,15,10,4,8,13,11,9,0,2,3] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step435243 : Forces 13 101 16 [1,6,0,10,4,8,13,11,9,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410823 : Forces 13 101 15 [1,6,0,10,4,8,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step435241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362426 : Forces 13 101 14 [1,6,0,10,4,8,13,11,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step410823
  decide +kernel

theorem step362427 : Forces 13 101 14 [1,6,0,10,4,8,0,11,9,13,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step277878 : Forces 13 101 13 [1,6,0,10,4,8,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step362424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362426⟩, True.intro⟩, True.intro⟩, step362427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190204 : Forces 13 101 12 [1,6,0,10,4,8,0,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277878
  decide +kernel

theorem step190205 : Forces 13 101 12 [1,6,0,10,4,8,0,0,9,11,2,3] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step119515 : Forces 13 101 11 [1,6,0,10,4,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190203⟩, step190204⟩, True.intro⟩, step190205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190206 : Forces 13 101 12 [1,6,0,0,4,8,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step190207 : Forces 13 101 12 [1,6,11,0,4,8,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step362428 : Forces 13 101 14 [1,6,0,11,4,8,10,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362429 : Forces 13 101 14 [1,6,13,11,4,8,10,0,9,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step362430 : Forces 13 101 14 [1,6,0,11,4,8,10,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step362431 : Forces 13 101 14 [1,6,0,11,4,8,10,0,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277879 : Forces 13 101 13 [1,6,0,11,4,8,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step362428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362430⟩, True.intro⟩, step362431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190208 : Forces 13 101 12 [1,6,0,11,4,8,10,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277879
  decide +kernel

theorem step362432 : Forces 13 101 14 [1,6,0,0,4,8,10,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362433 : Forces 13 101 14 [1,6,13,0,4,8,10,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step410824 : Forces 13 101 15 [1,6,0,13,4,8,10,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410825 : Forces 13 101 15 [1,6,14,13,4,8,10,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410826 : Forces 13 101 15 [1,6,0,13,4,8,10,11,9,14,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step362434 : Forces 13 101 14 [1,6,0,13,4,8,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step410824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362435 : Forces 13 101 14 [1,6,0,0,4,8,10,11,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277880 : Forces 13 101 13 [1,6,0,0,4,8,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step362432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362433⟩, step362434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190209 : Forces 13 101 12 [1,6,0,0,4,8,10,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277880
  decide +kernel

theorem step190210 : Forces 13 101 12 [1,6,0,0,4,8,10,0,9,11,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step119516 : Forces 13 101 11 [1,6,0,0,4,8,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190207⟩, step190208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190209⟩, True.intro⟩, step190210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190211 : Forces 13 101 12 [1,6,0,0,4,8,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step362436 : Forces 13 101 14 [1,6,11,0,4,8,0,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362437 : Forces 13 101 14 [1,6,11,13,4,8,0,10,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step410827 : Forces 13 101 15 [1,6,11,0,4,8,13,10,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410828 : Forces 13 101 15 [1,6,11,14,4,8,13,10,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step410829 : Forces 13 101 15 [1,6,11,0,4,8,13,10,9,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362438 : Forces 13 101 14 [1,6,11,0,4,8,13,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step410827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362439 : Forces 13 101 14 [1,6,11,0,4,8,0,10,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step277881 : Forces 13 101 13 [1,6,11,0,4,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step362436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362437⟩, True.intro⟩, True.intro⟩, step362438⟩, True.intro⟩, True.intro⟩, step362439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190212 : Forces 13 101 12 [1,6,11,0,4,8,0,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277881
  decide +kernel

theorem step362440 : Forces 13 101 14 [1,6,0,11,4,8,0,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362441 : Forces 13 101 14 [1,6,13,11,4,8,0,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362442 : Forces 13 101 14 [1,6,0,11,4,8,13,10,9,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step362443 : Forces 13 101 14 [1,6,0,11,4,8,0,10,9,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step277882 : Forces 13 101 13 [1,6,0,11,4,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step362440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362442⟩, True.intro⟩, True.intro⟩, step362443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190213 : Forces 13 101 12 [1,6,0,11,4,8,0,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step277882
  decide +kernel

theorem step190214 : Forces 13 101 12 [1,6,0,0,4,8,11,10,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step410830 : Forces 13 101 15 [1,6,0,0,4,8,0,10,9,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step410831 : Forces 13 101 15 [1,6,14,0,4,8,0,10,9,11,2,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step435244 : Forces 13 101 16 [1,6,0,14,4,8,0,10,9,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step435245 : Forces 13 101 16 [1,6,15,14,4,8,0,10,9,11,2,3] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step435246 : Forces 13 101 16 [1,6,0,14,4,8,15,10,9,11,2,3] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step410832 : Forces 13 101 15 [1,6,0,14,4,8,0,10,9,11,2,3] [] Required := by
  refine splitGap ?_ step435244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410833 : Forces 13 101 15 [1,6,0,0,4,8,14,10,9,11,2,3] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step362444 : Forces 13 101 14 [1,6,0,0,4,8,0,10,9,11,2,3] [] Required := by
  refine splitGap ?_ step410830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410831⟩, step410832⟩, True.intro⟩, True.intro⟩, step410833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277883 : Forces 13 101 13 [1,6,0,0,4,8,0,10,9,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362444
  decide +kernel

theorem step190215 : Forces 13 101 12 [1,6,0,0,4,8,0,10,9,11,2,3] [] Required := by
  refine advance 4 6 ?_ step277883
  decide +kernel

theorem step119517 : Forces 13 101 11 [1,6,0,0,4,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step190211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190212⟩, step190213⟩, True.intro⟩, True.intro⟩, step190214⟩, True.intro⟩, True.intro⟩, step190215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119518 : Forces 13 101 11 [1,6,0,0,4,8,0,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step64935 : Forces 13 101 10 [1,6,0,0,4,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119514⟩, step119515⟩, True.intro⟩, True.intro⟩, step119516⟩, step119517⟩, True.intro⟩, step119518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64936 : Forces 13 101 10 [1,6,0,0,4,8,0,0,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x4d11ce71618c6),(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step64937 : Forces 13 101 10 [1,6,0,0,4,0,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step119519 : Forces 13 101 11 [1,6,9,0,4,0,8,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step119520 : Forces 13 101 11 [1,6,9,10,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step190216 : Forces 13 101 12 [1,6,9,0,4,10,8,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step190217 : Forces 13 101 12 [1,6,9,11,4,10,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step277884 : Forces 13 101 13 [1,6,9,0,4,10,8,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step277885 : Forces 13 101 13 [1,6,9,12,4,10,8,11,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362445 : Forces 13 101 14 [1,6,9,0,4,10,8,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362446 : Forces 13 101 14 [1,6,9,13,4,10,8,11,12,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step362447 : Forces 13 101 14 [1,6,9,0,4,10,8,11,12,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277886 : Forces 13 101 13 [1,6,9,0,4,10,8,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step362445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277887 : Forces 13 101 13 [1,6,9,0,4,10,8,11,0,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190218 : Forces 13 101 12 [1,6,9,0,4,10,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step277884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277886⟩, step277887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277888 : Forces 13 101 13 [1,6,9,0,4,10,8,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step277889 : Forces 13 101 13 [1,6,9,12,4,10,8,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362448 : Forces 13 101 14 [1,6,9,0,4,10,8,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362449 : Forces 13 101 14 [1,6,9,13,4,10,8,12,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step362450 : Forces 13 101 14 [1,6,9,0,4,10,8,12,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277890 : Forces 13 101 13 [1,6,9,0,4,10,8,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step362448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277891 : Forces 13 101 13 [1,6,9,0,4,10,8,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190219 : Forces 13 101 12 [1,6,9,0,4,10,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step277888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277890⟩, True.intro⟩, step277891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190220 : Forces 13 101 12 [1,6,9,0,4,10,8,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119521 : Forces 13 101 11 [1,6,9,0,4,10,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190218⟩, step190219⟩, step190220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190221 : Forces 13 101 12 [1,6,9,0,4,0,8,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190222 : Forces 13 101 12 [1,6,9,11,4,0,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step190223 : Forces 13 101 12 [1,6,9,0,4,11,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step277892 : Forces 13 101 13 [1,6,9,0,4,0,8,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step277893 : Forces 13 101 13 [1,6,9,12,4,0,8,10,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step277894 : Forces 13 101 13 [1,6,9,0,4,12,8,10,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step362451 : Forces 13 101 14 [1,6,9,0,4,0,8,10,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step362452 : Forces 13 101 14 [1,6,9,13,4,0,8,10,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step362453 : Forces 13 101 14 [1,6,9,0,4,13,8,10,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step277895 : Forces 13 101 13 [1,6,9,0,4,0,8,10,11,12,2,3] [] Required := by
  refine splitGap ?_ step362451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362452⟩, True.intro⟩, step362453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190224 : Forces 13 101 12 [1,6,9,0,4,0,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step277892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277893⟩, True.intro⟩, step277894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190225 : Forces 13 101 12 [1,6,9,0,4,0,8,10,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119522 : Forces 13 101 11 [1,6,9,0,4,0,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190222⟩, True.intro⟩, step190223⟩, True.intro⟩, True.intro⟩, step190224⟩, step190225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190226 : Forces 13 101 12 [1,6,9,0,4,0,8,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190227 : Forces 13 101 12 [1,6,9,11,4,0,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step190228 : Forces 13 101 12 [1,6,9,0,4,11,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step277896 : Forces 13 101 13 [1,6,9,0,4,0,8,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step277897 : Forces 13 101 13 [1,6,9,12,4,0,8,11,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step277898 : Forces 13 101 13 [1,6,9,0,4,12,8,11,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step362454 : Forces 13 101 14 [1,6,9,0,4,0,8,11,10,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step362455 : Forces 13 101 14 [1,6,9,13,4,0,8,11,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step362456 : Forces 13 101 14 [1,6,9,0,4,13,8,11,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step277899 : Forces 13 101 13 [1,6,9,0,4,0,8,11,10,12,2,3] [] Required := by
  refine splitGap ?_ step362454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362455⟩, True.intro⟩, step362456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190229 : Forces 13 101 12 [1,6,9,0,4,0,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277897⟩, True.intro⟩, step277898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190230 : Forces 13 101 12 [1,6,9,0,4,0,8,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119523 : Forces 13 101 11 [1,6,9,0,4,0,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190227⟩, True.intro⟩, step190228⟩, True.intro⟩, step190229⟩, True.intro⟩, step190230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119524 : Forces 13 101 11 [1,6,9,0,4,0,8,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step64938 : Forces 13 101 10 [1,6,9,0,4,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119520⟩, True.intro⟩, step119521⟩, True.intro⟩, step119522⟩, step119523⟩, step119524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119525 : Forces 13 101 11 [1,6,0,9,4,0,8,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step119526 : Forces 13 101 11 [1,6,10,9,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step190231 : Forces 13 101 12 [1,6,0,9,4,10,8,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step190232 : Forces 13 101 12 [1,6,11,9,4,10,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step277900 : Forces 13 101 13 [1,6,0,9,4,10,8,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277901 : Forces 13 101 13 [1,6,12,9,4,10,8,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step277902 : Forces 13 101 13 [1,6,0,9,4,10,8,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step277903 : Forces 13 101 13 [1,6,0,9,4,10,8,11,0,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190233 : Forces 13 101 12 [1,6,0,9,4,10,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step277900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277902⟩, step277903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277904 : Forces 13 101 13 [1,6,0,9,4,10,8,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277905 : Forces 13 101 13 [1,6,12,9,4,10,8,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step277906 : Forces 13 101 13 [1,6,0,9,4,10,8,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step277907 : Forces 13 101 13 [1,6,0,9,4,10,8,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190234 : Forces 13 101 12 [1,6,0,9,4,10,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step277904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277906⟩, True.intro⟩, step277907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190235 : Forces 13 101 12 [1,6,0,9,4,10,8,0,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119527 : Forces 13 101 11 [1,6,0,9,4,10,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190233⟩, step190234⟩, step190235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190236 : Forces 13 101 12 [1,6,0,9,4,0,8,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step190237 : Forces 13 101 12 [1,6,11,9,4,0,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step277908 : Forces 13 101 13 [1,6,0,9,4,11,8,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277909 : Forces 13 101 13 [1,6,12,9,4,11,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step410834 : Forces 13 101 15 [1,6,0,9,4,11,8,10,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410835 : Forces 13 101 15 [1,6,14,9,4,11,8,10,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step410836 : Forces 13 101 15 [1,6,0,9,4,11,8,10,12,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362457 : Forces 13 101 14 [1,6,0,9,4,11,8,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step410834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277910 : Forces 13 101 13 [1,6,0,9,4,11,8,10,12,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362457
  decide +kernel

theorem step277911 : Forces 13 101 13 [1,6,0,9,4,11,8,10,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step190238 : Forces 13 101 12 [1,6,0,9,4,11,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step277908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277910⟩, step277911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277912 : Forces 13 101 13 [1,6,0,9,4,0,8,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277913 : Forces 13 101 13 [1,6,12,9,4,0,8,10,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step410837 : Forces 13 101 15 [1,6,0,9,4,12,8,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410838 : Forces 13 101 15 [1,6,14,9,4,12,8,10,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step410839 : Forces 13 101 15 [1,6,0,9,4,12,8,10,11,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step362458 : Forces 13 101 14 [1,6,0,9,4,12,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step410837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277914 : Forces 13 101 13 [1,6,0,9,4,12,8,10,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362458
  decide +kernel

theorem step435247 : Forces 13 101 16 [1,6,0,9,4,0,8,10,11,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435248 : Forces 13 101 16 [1,6,15,9,4,0,8,10,11,12,2,3] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step435249 : Forces 13 101 16 [1,6,0,9,4,15,8,10,11,12,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step410840 : Forces 13 101 15 [1,6,0,9,4,0,8,10,11,12,2,3] [] Required := by
  refine splitGap ?_ step435247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435248⟩, True.intro⟩, True.intro⟩, step435249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362459 : Forces 13 101 14 [1,6,0,9,4,0,8,10,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410840
  decide +kernel

theorem step277915 : Forces 13 101 13 [1,6,0,9,4,0,8,10,11,12,2,3] [] Required := by
  refine advance 3 5 ?_ step362459
  decide +kernel

theorem step190239 : Forces 13 101 12 [1,6,0,9,4,0,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step277912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277913⟩, True.intro⟩, True.intro⟩, step277914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190240 : Forces 13 101 12 [1,6,0,9,4,0,8,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119528 : Forces 13 101 11 [1,6,0,9,4,0,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190237⟩, True.intro⟩, True.intro⟩, step190238⟩, True.intro⟩, True.intro⟩, step190239⟩, step190240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190241 : Forces 13 101 12 [1,6,0,9,4,0,8,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190242 : Forces 13 101 12 [1,6,11,9,4,0,8,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277916 : Forces 13 101 13 [1,6,0,9,4,11,8,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277917 : Forces 13 101 13 [1,6,12,9,4,11,8,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step410841 : Forces 13 101 15 [1,6,0,9,4,11,8,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410842 : Forces 13 101 15 [1,6,14,9,4,11,8,12,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step410843 : Forces 13 101 15 [1,6,0,9,4,11,8,12,10,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362460 : Forces 13 101 14 [1,6,0,9,4,11,8,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step410841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277918 : Forces 13 101 13 [1,6,0,9,4,11,8,12,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362460
  decide +kernel

theorem step277919 : Forces 13 101 13 [1,6,0,9,4,11,8,0,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step190243 : Forces 13 101 12 [1,6,0,9,4,11,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step277916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277918⟩, True.intro⟩, step277919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277920 : Forces 13 101 13 [1,6,0,9,4,0,8,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277921 : Forces 13 101 13 [1,6,12,9,4,0,8,11,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step410844 : Forces 13 101 15 [1,6,0,9,4,12,8,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410845 : Forces 13 101 15 [1,6,14,9,4,12,8,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step410846 : Forces 13 101 15 [1,6,0,9,4,12,8,11,10,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362461 : Forces 13 101 14 [1,6,0,9,4,12,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step410844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277922 : Forces 13 101 13 [1,6,0,9,4,12,8,11,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362461
  decide +kernel

theorem step435250 : Forces 13 101 16 [1,6,0,9,4,0,8,11,10,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435251 : Forces 13 101 16 [1,6,15,9,4,0,8,11,10,12,2,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step435252 : Forces 13 101 16 [1,6,0,9,4,15,8,11,10,12,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step410847 : Forces 13 101 15 [1,6,0,9,4,0,8,11,10,12,2,3] [] Required := by
  refine splitGap ?_ step435250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435251⟩, True.intro⟩, True.intro⟩, step435252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362462 : Forces 13 101 14 [1,6,0,9,4,0,8,11,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410847
  decide +kernel

theorem step277923 : Forces 13 101 13 [1,6,0,9,4,0,8,11,10,12,2,3] [] Required := by
  refine advance 3 5 ?_ step362462
  decide +kernel

theorem step190244 : Forces 13 101 12 [1,6,0,9,4,0,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277921⟩, True.intro⟩, True.intro⟩, step277922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190245 : Forces 13 101 12 [1,6,0,9,4,0,8,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119529 : Forces 13 101 11 [1,6,0,9,4,0,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190242⟩, True.intro⟩, True.intro⟩, step190243⟩, True.intro⟩, step190244⟩, True.intro⟩, step190245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119530 : Forces 13 101 11 [1,6,0,9,4,0,8,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step64939 : Forces 13 101 10 [1,6,0,9,4,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119526⟩, True.intro⟩, True.intro⟩, step119527⟩, True.intro⟩, step119528⟩, step119529⟩, step119530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119531 : Forces 13 101 11 [1,6,0,0,4,9,8,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step119532 : Forces 13 101 11 [1,6,10,0,4,9,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step190246 : Forces 13 101 12 [1,6,0,10,4,9,8,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step190247 : Forces 13 101 12 [1,6,11,10,4,9,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step277924 : Forces 13 101 13 [1,6,0,10,4,9,8,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277925 : Forces 13 101 13 [1,6,12,10,4,9,8,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step277926 : Forces 13 101 13 [1,6,0,10,4,9,8,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step277927 : Forces 13 101 13 [1,6,0,10,4,9,8,11,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190248 : Forces 13 101 12 [1,6,0,10,4,9,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step277924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277926⟩, step277927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277928 : Forces 13 101 13 [1,6,0,10,4,9,8,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277929 : Forces 13 101 13 [1,6,12,10,4,9,8,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step277930 : Forces 13 101 13 [1,6,0,10,4,9,8,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step277931 : Forces 13 101 13 [1,6,0,10,4,9,8,0,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190249 : Forces 13 101 12 [1,6,0,10,4,9,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step277928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277930⟩, True.intro⟩, step277931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190250 : Forces 13 101 12 [1,6,0,10,4,9,8,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119533 : Forces 13 101 11 [1,6,0,10,4,9,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190248⟩, step190249⟩, step190250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190251 : Forces 13 101 12 [1,6,0,0,4,9,8,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190252 : Forces 13 101 12 [1,6,11,0,4,9,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step277932 : Forces 13 101 13 [1,6,0,11,4,9,8,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277933 : Forces 13 101 13 [1,6,12,11,4,9,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step410848 : Forces 13 101 15 [1,6,0,11,4,9,8,10,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410849 : Forces 13 101 15 [1,6,14,11,4,9,8,10,12,0,2,3] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step410850 : Forces 13 101 15 [1,6,0,11,4,9,8,10,12,14,2,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step362463 : Forces 13 101 14 [1,6,0,11,4,9,8,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step410848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277934 : Forces 13 101 13 [1,6,0,11,4,9,8,10,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362463
  decide +kernel

theorem step277935 : Forces 13 101 13 [1,6,0,11,4,9,8,10,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190253 : Forces 13 101 12 [1,6,0,11,4,9,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step277932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277934⟩, step277935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190254 : Forces 13 101 12 [1,6,0,0,4,9,8,10,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step190255 : Forces 13 101 12 [1,6,0,0,4,9,8,10,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119534 : Forces 13 101 11 [1,6,0,0,4,9,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190252⟩, step190253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190254⟩, step190255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190256 : Forces 13 101 12 [1,6,0,0,4,9,8,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step190257 : Forces 13 101 12 [1,6,11,0,4,9,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step277936 : Forces 13 101 13 [1,6,0,11,4,9,8,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277937 : Forces 13 101 13 [1,6,12,11,4,9,8,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step410851 : Forces 13 101 15 [1,6,0,11,4,9,8,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410852 : Forces 13 101 15 [1,6,14,11,4,9,8,12,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step410853 : Forces 13 101 15 [1,6,0,11,4,9,8,12,10,14,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step362464 : Forces 13 101 14 [1,6,0,11,4,9,8,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step410851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277938 : Forces 13 101 13 [1,6,0,11,4,9,8,12,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362464
  decide +kernel

theorem step277939 : Forces 13 101 13 [1,6,0,11,4,9,8,0,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190258 : Forces 13 101 12 [1,6,0,11,4,9,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step277936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277938⟩, True.intro⟩, step277939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190259 : Forces 13 101 12 [1,6,0,0,4,9,8,11,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step190260 : Forces 13 101 12 [1,6,0,0,4,9,8,0,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119535 : Forces 13 101 11 [1,6,0,0,4,9,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190257⟩, step190258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190259⟩, True.intro⟩, step190260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119536 : Forces 13 101 11 [1,6,0,0,4,9,8,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step64940 : Forces 13 101 10 [1,6,0,0,4,9,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119532⟩, step119533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119534⟩, step119535⟩, step119536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119537 : Forces 13 101 11 [1,6,0,0,4,0,8,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step119538 : Forces 13 101 11 [1,6,10,0,4,0,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step190261 : Forces 13 101 12 [1,6,0,10,4,0,8,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step190262 : Forces 13 101 12 [1,6,11,10,4,0,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step277940 : Forces 13 101 13 [1,6,0,10,4,11,8,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277941 : Forces 13 101 13 [1,6,12,10,4,11,8,9,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step362465 : Forces 13 101 14 [1,6,0,10,4,11,8,9,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362466 : Forces 13 101 14 [1,6,13,10,4,11,8,9,12,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step362467 : Forces 13 101 14 [1,6,0,10,4,11,8,9,12,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step277942 : Forces 13 101 13 [1,6,0,10,4,11,8,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step362465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277943 : Forces 13 101 13 [1,6,0,10,4,11,8,9,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190263 : Forces 13 101 12 [1,6,0,10,4,11,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step277940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277942⟩, step277943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277944 : Forces 13 101 13 [1,6,0,10,4,0,8,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277945 : Forces 13 101 13 [1,6,12,10,4,0,8,9,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step277946 : Forces 13 101 13 [1,6,0,10,4,12,8,9,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step277947 : Forces 13 101 13 [1,6,0,10,4,0,8,9,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190264 : Forces 13 101 12 [1,6,0,10,4,0,8,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step277944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277945⟩, True.intro⟩, True.intro⟩, step277946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277948 : Forces 13 101 13 [1,6,0,10,4,0,8,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step277949 : Forces 13 101 13 [1,6,12,10,4,0,8,9,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step277950 : Forces 13 101 13 [1,6,0,10,4,12,8,9,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step435253 : Forces 13 101 16 [1,6,0,10,4,0,8,9,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435254 : Forces 13 101 16 [1,6,15,10,4,0,8,9,12,11,2,3] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step435255 : Forces 13 101 16 [1,6,0,10,4,15,8,9,12,11,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step410854 : Forces 13 101 15 [1,6,0,10,4,0,8,9,12,11,2,3] [] Required := by
  refine splitGap ?_ step435253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435254⟩, True.intro⟩, True.intro⟩, step435255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362468 : Forces 13 101 14 [1,6,0,10,4,0,8,9,12,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410854
  decide +kernel

theorem step277951 : Forces 13 101 13 [1,6,0,10,4,0,8,9,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362468
  decide +kernel

theorem step190265 : Forces 13 101 12 [1,6,0,10,4,0,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step277948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277949⟩, True.intro⟩, True.intro⟩, step277950⟩, True.intro⟩, True.intro⟩, step277951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119539 : Forces 13 101 11 [1,6,0,10,4,0,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190262⟩, True.intro⟩, True.intro⟩, step190263⟩, True.intro⟩, True.intro⟩, step190264⟩, step190265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190266 : Forces 13 101 12 [1,6,0,0,4,10,8,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190267 : Forces 13 101 12 [1,6,11,0,4,10,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step277952 : Forces 13 101 13 [1,6,0,11,4,10,8,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277953 : Forces 13 101 13 [1,6,12,11,4,10,8,9,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step362469 : Forces 13 101 14 [1,6,0,11,4,10,8,9,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362470 : Forces 13 101 14 [1,6,13,11,4,10,8,9,12,0,2,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step362471 : Forces 13 101 14 [1,6,0,11,4,10,8,9,12,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277954 : Forces 13 101 13 [1,6,0,11,4,10,8,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step362469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277955 : Forces 13 101 13 [1,6,0,11,4,10,8,9,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190268 : Forces 13 101 12 [1,6,0,11,4,10,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step277952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277954⟩, step277955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277956 : Forces 13 101 13 [1,6,0,0,4,10,8,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step277957 : Forces 13 101 13 [1,6,12,0,4,10,8,9,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step362472 : Forces 13 101 14 [1,6,0,12,4,10,8,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362473 : Forces 13 101 14 [1,6,13,12,4,10,8,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362474 : Forces 13 101 14 [1,6,0,12,4,10,8,9,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277958 : Forces 13 101 13 [1,6,0,12,4,10,8,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step362472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277959 : Forces 13 101 13 [1,6,0,0,4,10,8,9,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190269 : Forces 13 101 12 [1,6,0,0,4,10,8,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step277956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277957⟩, step277958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277960 : Forces 13 101 13 [1,6,0,0,4,10,8,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step277961 : Forces 13 101 13 [1,6,12,0,4,10,8,9,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step277962 : Forces 13 101 13 [1,6,0,12,4,10,8,9,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step277963 : Forces 13 101 13 [1,6,0,0,4,10,8,9,12,11,2,3] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step190270 : Forces 13 101 12 [1,6,0,0,4,10,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step277960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277961⟩, step277962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119540 : Forces 13 101 11 [1,6,0,0,4,10,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190267⟩, step190268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190269⟩, step190270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190271 : Forces 13 101 12 [1,6,0,0,4,0,8,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step190272 : Forces 13 101 12 [1,6,11,0,4,0,8,9,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step277964 : Forces 13 101 13 [1,6,0,11,4,0,8,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277965 : Forces 13 101 13 [1,6,12,11,4,0,8,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step277966 : Forces 13 101 13 [1,6,0,11,4,12,8,9,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step277967 : Forces 13 101 13 [1,6,0,11,4,0,8,9,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190273 : Forces 13 101 12 [1,6,0,11,4,0,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step277964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277965⟩, True.intro⟩, True.intro⟩, step277966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190274 : Forces 13 101 12 [1,6,0,0,4,11,8,9,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step277968 : Forces 13 101 13 [1,6,0,0,4,0,8,9,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step277969 : Forces 13 101 13 [1,6,12,0,4,0,8,9,10,11,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step277970 : Forces 13 101 13 [1,6,0,12,4,0,8,9,10,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step277971 : Forces 13 101 13 [1,6,0,0,4,12,8,9,10,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step190275 : Forces 13 101 12 [1,6,0,0,4,0,8,9,10,11,2,3] [] Required := by
  refine splitGap ?_ step277968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277969⟩, step277970⟩, True.intro⟩, step277971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119541 : Forces 13 101 11 [1,6,0,0,4,0,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step190271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190272⟩, step190273⟩, True.intro⟩, step190274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190276 : Forces 13 101 12 [1,6,0,0,4,0,8,9,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step190277 : Forces 13 101 12 [1,6,11,0,4,0,8,9,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step190278 : Forces 13 101 12 [1,6,0,11,4,0,8,9,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step190279 : Forces 13 101 12 [1,6,0,0,4,11,8,9,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step362475 : Forces 13 101 14 [1,6,0,0,4,0,8,9,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step362476 : Forces 13 101 14 [1,6,13,0,4,0,8,9,11,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362477 : Forces 13 101 14 [1,6,0,13,4,0,8,9,11,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step362478 : Forces 13 101 14 [1,6,0,0,4,13,8,9,11,10,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step277972 : Forces 13 101 13 [1,6,0,0,4,0,8,9,11,10,2,3] [] Required := by
  refine splitGap ?_ step362475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362476⟩, step362477⟩, True.intro⟩, step362478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190280 : Forces 13 101 12 [1,6,0,0,4,0,8,9,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277972
  decide +kernel

theorem step119542 : Forces 13 101 11 [1,6,0,0,4,0,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step190276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190277⟩, step190278⟩, True.intro⟩, step190279⟩, True.intro⟩, True.intro⟩, step190280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64941 : Forces 13 101 10 [1,6,0,0,4,0,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119538⟩, step119539⟩, True.intro⟩, step119540⟩, True.intro⟩, True.intro⟩, step119541⟩, step119542⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
