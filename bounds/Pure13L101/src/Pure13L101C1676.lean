import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step152086 : Forces 13 101 11 [1,6,0,0,8,0,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step232496 : Forces 13 101 12 [1,6,10,0,8,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step327299 : Forces 13 101 13 [1,6,10,11,8,0,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step427636 : Forces 13 101 15 [1,6,10,11,8,12,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427637 : Forces 13 101 15 [1,6,10,11,8,12,14,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step427638 : Forces 13 101 15 [1,6,10,11,8,12,0,4,9,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393232 : Forces 13 101 14 [1,6,10,11,8,12,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427637⟩, True.intro⟩, True.intro⟩, step427638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327300 : Forces 13 101 13 [1,6,10,11,8,12,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393232
  decide +kernel

theorem step327301 : Forces 13 101 13 [1,6,10,11,8,0,12,4,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327302 : Forces 13 101 13 [1,6,10,11,8,0,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232497 : Forces 13 101 12 [1,6,10,11,8,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327300⟩, step327301⟩, True.intro⟩, True.intro⟩, step327302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327303 : Forces 13 101 13 [1,6,10,0,8,11,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427639 : Forces 13 101 15 [1,6,10,12,8,11,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427640 : Forces 13 101 15 [1,6,10,12,8,11,14,4,9,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step427641 : Forces 13 101 15 [1,6,10,12,8,11,0,4,9,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393233 : Forces 13 101 14 [1,6,10,12,8,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427640⟩, True.intro⟩, True.intro⟩, step427641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327304 : Forces 13 101 13 [1,6,10,12,8,11,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393233
  decide +kernel

theorem step327305 : Forces 13 101 13 [1,6,10,0,8,11,12,4,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327306 : Forces 13 101 13 [1,6,10,0,8,11,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232498 : Forces 13 101 12 [1,6,10,0,8,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327304⟩, True.intro⟩, True.intro⟩, step327305⟩, True.intro⟩, True.intro⟩, step327306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327307 : Forces 13 101 13 [1,6,10,0,8,0,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step427642 : Forces 13 101 15 [1,6,10,12,8,0,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427643 : Forces 13 101 15 [1,6,10,12,8,14,11,4,9,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step427644 : Forces 13 101 15 [1,6,10,12,8,0,11,4,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393234 : Forces 13 101 14 [1,6,10,12,8,0,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327308 : Forces 13 101 13 [1,6,10,12,8,0,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393234
  decide +kernel

theorem step427645 : Forces 13 101 15 [1,6,10,0,8,12,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427646 : Forces 13 101 15 [1,6,10,14,8,12,11,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step427647 : Forces 13 101 15 [1,6,10,0,8,12,11,4,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393235 : Forces 13 101 14 [1,6,10,0,8,12,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327309 : Forces 13 101 13 [1,6,10,0,8,12,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393235
  decide +kernel

theorem step327310 : Forces 13 101 13 [1,6,10,0,8,0,11,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232499 : Forces 13 101 12 [1,6,10,0,8,0,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327308⟩, True.intro⟩, step327309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232500 : Forces 13 101 12 [1,6,10,0,8,0,0,4,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152087 : Forces 13 101 11 [1,6,10,0,8,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232497⟩, True.intro⟩, step232498⟩, step232499⟩, True.intro⟩, True.intro⟩, step232500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232501 : Forces 13 101 12 [1,6,0,10,8,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step232502 : Forces 13 101 12 [1,6,11,10,8,0,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step327311 : Forces 13 101 13 [1,6,0,10,8,11,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327312 : Forces 13 101 13 [1,6,12,10,8,11,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step427648 : Forces 13 101 15 [1,6,0,10,8,11,12,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427649 : Forces 13 101 15 [1,6,14,10,8,11,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step427650 : Forces 13 101 15 [1,6,0,10,8,11,12,4,9,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393236 : Forces 13 101 14 [1,6,0,10,8,11,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327313 : Forces 13 101 13 [1,6,0,10,8,11,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393236
  decide +kernel

theorem step327314 : Forces 13 101 13 [1,6,0,10,8,11,0,4,9,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step232503 : Forces 13 101 12 [1,6,0,10,8,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327313⟩, True.intro⟩, True.intro⟩, step327314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327315 : Forces 13 101 13 [1,6,0,10,8,0,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327316 : Forces 13 101 13 [1,6,12,10,8,0,11,4,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step427651 : Forces 13 101 15 [1,6,0,10,8,12,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427652 : Forces 13 101 15 [1,6,14,10,8,12,11,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step427653 : Forces 13 101 15 [1,6,0,10,8,12,11,4,9,14,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step393237 : Forces 13 101 14 [1,6,0,10,8,12,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327317 : Forces 13 101 13 [1,6,0,10,8,12,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393237
  decide +kernel

theorem step327318 : Forces 13 101 13 [1,6,0,10,8,0,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232504 : Forces 13 101 12 [1,6,0,10,8,0,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327316⟩, True.intro⟩, True.intro⟩, step327317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232505 : Forces 13 101 12 [1,6,0,10,8,0,0,4,9,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step152088 : Forces 13 101 11 [1,6,0,10,8,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232502⟩, True.intro⟩, True.intro⟩, step232503⟩, step232504⟩, True.intro⟩, True.intro⟩, step232505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232506 : Forces 13 101 12 [1,6,0,0,8,10,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step232507 : Forces 13 101 12 [1,6,11,0,8,10,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step327319 : Forces 13 101 13 [1,6,0,11,8,10,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327320 : Forces 13 101 13 [1,6,12,11,8,10,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step427654 : Forces 13 101 15 [1,6,0,11,8,10,12,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427655 : Forces 13 101 15 [1,6,14,11,8,10,12,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step427656 : Forces 13 101 15 [1,6,0,11,8,10,12,4,9,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393238 : Forces 13 101 14 [1,6,0,11,8,10,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327321 : Forces 13 101 13 [1,6,0,11,8,10,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393238
  decide +kernel

theorem step327322 : Forces 13 101 13 [1,6,0,11,8,10,0,4,9,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step232508 : Forces 13 101 12 [1,6,0,11,8,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327321⟩, True.intro⟩, True.intro⟩, step327322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327323 : Forces 13 101 13 [1,6,0,0,8,10,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327324 : Forces 13 101 13 [1,6,12,0,8,10,11,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step427657 : Forces 13 101 15 [1,6,0,12,8,10,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427658 : Forces 13 101 15 [1,6,14,12,8,10,11,4,9,0,3,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step427659 : Forces 13 101 15 [1,6,0,12,8,10,11,4,9,14,3,2] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step393239 : Forces 13 101 14 [1,6,0,12,8,10,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327325 : Forces 13 101 13 [1,6,0,12,8,10,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393239
  decide +kernel

theorem step327326 : Forces 13 101 13 [1,6,0,0,8,10,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232509 : Forces 13 101 12 [1,6,0,0,8,10,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327324⟩, step327325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232510 : Forces 13 101 12 [1,6,0,0,8,10,0,4,9,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step152089 : Forces 13 101 11 [1,6,0,0,8,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232507⟩, step232508⟩, True.intro⟩, True.intro⟩, step232509⟩, True.intro⟩, True.intro⟩, step232510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232511 : Forces 13 101 12 [1,6,0,0,8,0,10,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step327327 : Forces 13 101 13 [1,6,11,0,8,0,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step327328 : Forces 13 101 13 [1,6,11,12,8,0,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step442747 : Forces 13 101 16 [1,6,11,0,8,12,10,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442748 : Forces 13 101 16 [1,6,11,15,8,12,10,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step442749 : Forces 13 101 16 [1,6,11,0,8,12,10,4,9,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step427660 : Forces 13 101 15 [1,6,11,0,8,12,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393240 : Forces 13 101 14 [1,6,11,0,8,12,10,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427660
  decide +kernel

theorem step327329 : Forces 13 101 13 [1,6,11,0,8,12,10,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393240
  decide +kernel

theorem step327330 : Forces 13 101 13 [1,6,11,0,8,0,10,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232512 : Forces 13 101 12 [1,6,11,0,8,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327328⟩, True.intro⟩, step327329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327331 : Forces 13 101 13 [1,6,0,11,8,0,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327332 : Forces 13 101 13 [1,6,12,11,8,0,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step442750 : Forces 13 101 16 [1,6,0,11,8,12,10,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442751 : Forces 13 101 16 [1,6,15,11,8,12,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step442752 : Forces 13 101 16 [1,6,0,11,8,12,10,4,9,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step427661 : Forces 13 101 15 [1,6,0,11,8,12,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393241 : Forces 13 101 14 [1,6,0,11,8,12,10,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427661
  decide +kernel

theorem step327333 : Forces 13 101 13 [1,6,0,11,8,12,10,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393241
  decide +kernel

theorem step327334 : Forces 13 101 13 [1,6,0,11,8,0,10,4,9,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step232513 : Forces 13 101 12 [1,6,0,11,8,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327332⟩, True.intro⟩, True.intro⟩, step327333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327335 : Forces 13 101 13 [1,6,0,0,8,11,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327336 : Forces 13 101 13 [1,6,12,0,8,11,10,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step442753 : Forces 13 101 16 [1,6,0,12,8,11,10,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442754 : Forces 13 101 16 [1,6,15,12,8,11,10,4,9,0,3,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step442755 : Forces 13 101 16 [1,6,0,12,8,11,10,4,9,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step427662 : Forces 13 101 15 [1,6,0,12,8,11,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393242 : Forces 13 101 14 [1,6,0,12,8,11,10,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427662
  decide +kernel

theorem step327337 : Forces 13 101 13 [1,6,0,12,8,11,10,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393242
  decide +kernel

theorem step327338 : Forces 13 101 13 [1,6,0,0,8,11,10,4,9,12,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step232514 : Forces 13 101 12 [1,6,0,0,8,11,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327336⟩, step327337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232515 : Forces 13 101 12 [1,6,0,0,8,0,10,4,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152090 : Forces 13 101 11 [1,6,0,0,8,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232512⟩, step232513⟩, True.intro⟩, step232514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152091 : Forces 13 101 11 [1,6,0,0,8,0,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89404 : Forces 13 101 10 [1,6,0,0,8,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152087⟩, step152088⟩, True.intro⟩, step152089⟩, step152090⟩, True.intro⟩, True.intro⟩, step152091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152092 : Forces 13 101 11 [1,6,0,0,8,0,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step152093 : Forces 13 101 11 [1,6,10,0,8,0,0,4,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step232516 : Forces 13 101 12 [1,6,0,10,8,0,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step232517 : Forces 13 101 12 [1,6,11,10,8,0,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step393243 : Forces 13 101 14 [1,6,0,10,8,11,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step393244 : Forces 13 101 14 [1,6,13,10,8,11,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step442756 : Forces 13 101 16 [1,6,0,10,8,11,13,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442757 : Forces 13 101 16 [1,6,15,10,8,11,13,4,0,9,3,2] [] Required := by
  refine collision 0 4 4 7 32 ?_
  decide +kernel

theorem step442758 : Forces 13 101 16 [1,6,0,10,8,11,13,4,15,9,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step427663 : Forces 13 101 15 [1,6,0,10,8,11,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393245 : Forces 13 101 14 [1,6,0,10,8,11,13,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427663
  decide +kernel

theorem step393246 : Forces 13 101 14 [1,6,0,10,8,11,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 7 11 29 ?_
  decide +kernel

theorem step327339 : Forces 13 101 13 [1,6,0,10,8,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393245⟩, True.intro⟩, step393246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232518 : Forces 13 101 12 [1,6,0,10,8,11,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327339
  decide +kernel

theorem step393247 : Forces 13 101 14 [1,6,0,10,8,0,11,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448768 : Forces 13 101 17 [1,6,13,10,8,0,11,4,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448769 : Forces 13 101 17 [1,6,13,10,8,16,11,4,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step448770 : Forces 13 101 17 [1,6,13,10,8,0,11,4,16,9,3,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step442759 : Forces 13 101 16 [1,6,13,10,8,0,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step448768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448769⟩, True.intro⟩, True.intro⟩, step448770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427664 : Forces 13 101 15 [1,6,13,10,8,0,11,4,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step442759
  decide +kernel

theorem step393248 : Forces 13 101 14 [1,6,13,10,8,0,11,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427664
  decide +kernel

theorem step448771 : Forces 13 101 17 [1,6,0,10,8,13,11,4,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448772 : Forces 13 101 17 [1,6,16,10,8,13,11,4,0,9,3,2] [] Required := by
  refine collision 1 4 4 7 32 ?_
  decide +kernel

theorem step448773 : Forces 13 101 17 [1,6,0,10,8,13,11,4,16,9,3,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step442760 : Forces 13 101 16 [1,6,0,10,8,13,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step448771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427665 : Forces 13 101 15 [1,6,0,10,8,13,11,4,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step442760
  decide +kernel

theorem step393249 : Forces 13 101 14 [1,6,0,10,8,13,11,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427665
  decide +kernel

theorem step393250 : Forces 13 101 14 [1,6,0,10,8,0,11,4,13,9,3,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step327340 : Forces 13 101 13 [1,6,0,10,8,0,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393248⟩, True.intro⟩, True.intro⟩, step393249⟩, True.intro⟩, True.intro⟩, step393250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232519 : Forces 13 101 12 [1,6,0,10,8,0,11,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327340
  decide +kernel

theorem step232520 : Forces 13 101 12 [1,6,0,10,8,0,0,4,11,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] ?_
  decide +kernel

theorem step152094 : Forces 13 101 11 [1,6,0,10,8,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step232516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232517⟩, True.intro⟩, True.intro⟩, step232518⟩, step232519⟩, True.intro⟩, step232520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232521 : Forces 13 101 12 [1,6,0,0,8,10,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step232522 : Forces 13 101 12 [1,6,11,0,8,10,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step393251 : Forces 13 101 14 [1,6,0,11,8,10,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step393252 : Forces 13 101 14 [1,6,13,11,8,10,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step442761 : Forces 13 101 16 [1,6,0,11,8,10,13,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448774 : Forces 13 101 17 [1,6,15,11,8,10,13,4,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step448775 : Forces 13 101 17 [1,6,15,11,8,10,13,4,16,9,3,2] [] Required := by
  refine collision 2 5 7 12 34 ?_
  decide +kernel

theorem step442762 : Forces 13 101 16 [1,6,15,11,8,10,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step448774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442763 : Forces 13 101 16 [1,6,0,11,8,10,13,4,15,9,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step427666 : Forces 13 101 15 [1,6,0,11,8,10,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393253 : Forces 13 101 14 [1,6,0,11,8,10,13,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427666
  decide +kernel

theorem step393254 : Forces 13 101 14 [1,6,0,11,8,10,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 7 11 29 ?_
  decide +kernel

theorem step327341 : Forces 13 101 13 [1,6,0,11,8,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393253⟩, True.intro⟩, step393254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232523 : Forces 13 101 12 [1,6,0,11,8,10,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327341
  decide +kernel

theorem step393255 : Forces 13 101 14 [1,6,0,0,8,10,11,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step393256 : Forces 13 101 14 [1,6,13,0,8,10,11,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02108),(1,p 0x2108)] ?_
  decide +kernel

theorem step393257 : Forces 13 101 14 [1,6,0,13,8,10,11,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step393258 : Forces 13 101 14 [1,6,0,0,8,10,11,4,13,9,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step327342 : Forces 13 101 13 [1,6,0,0,8,10,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393256⟩, step393257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232524 : Forces 13 101 12 [1,6,0,0,8,10,11,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327342
  decide +kernel

theorem step232525 : Forces 13 101 12 [1,6,0,0,8,10,0,4,11,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step152095 : Forces 13 101 11 [1,6,0,0,8,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step232521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232522⟩, step232523⟩, True.intro⟩, True.intro⟩, step232524⟩, True.intro⟩, step232525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152096 : Forces 13 101 11 [1,6,0,0,8,0,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152097 : Forces 13 101 11 [1,6,0,0,8,0,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89405 : Forces 13 101 10 [1,6,0,0,8,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152093⟩, step152094⟩, True.intro⟩, step152095⟩, step152096⟩, True.intro⟩, step152097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89406 : Forces 13 101 10 [1,6,0,0,0,8,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step152098 : Forces 13 101 11 [1,6,9,0,0,8,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step232526 : Forces 13 101 12 [1,6,9,10,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step232527 : Forces 13 101 12 [1,6,9,10,11,8,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step232528 : Forces 13 101 12 [1,6,9,10,0,8,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232529 : Forces 13 101 12 [1,6,9,10,0,8,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232530 : Forces 13 101 12 [1,6,9,10,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152099 : Forces 13 101 11 [1,6,9,10,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232527⟩, True.intro⟩, step232528⟩, True.intro⟩, step232529⟩, step232530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232531 : Forces 13 101 12 [1,6,9,0,10,8,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step327343 : Forces 13 101 13 [1,6,9,11,10,8,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step327344 : Forces 13 101 13 [1,6,9,11,10,8,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327345 : Forces 13 101 13 [1,6,9,11,10,8,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327346 : Forces 13 101 13 [1,6,9,11,10,8,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232532 : Forces 13 101 12 [1,6,9,11,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327344⟩, True.intro⟩, step327345⟩, step327346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232533 : Forces 13 101 12 [1,6,9,0,10,8,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232534 : Forces 13 101 12 [1,6,9,0,10,8,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232535 : Forces 13 101 12 [1,6,9,0,10,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152100 : Forces 13 101 11 [1,6,9,0,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232532⟩, True.intro⟩, True.intro⟩, step232533⟩, True.intro⟩, step232534⟩, step232535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232536 : Forces 13 101 12 [1,6,9,0,0,8,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step327347 : Forces 13 101 13 [1,6,9,11,0,8,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step327348 : Forces 13 101 13 [1,6,9,11,12,8,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step327349 : Forces 13 101 13 [1,6,9,11,0,8,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327350 : Forces 13 101 13 [1,6,9,11,0,8,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232537 : Forces 13 101 12 [1,6,9,11,0,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327349⟩, step327350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327351 : Forces 13 101 13 [1,6,9,0,11,8,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step393259 : Forces 13 101 14 [1,6,9,12,11,8,10,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step393260 : Forces 13 101 14 [1,6,9,12,11,8,10,4,13,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step393261 : Forces 13 101 14 [1,6,9,12,11,8,10,4,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327352 : Forces 13 101 13 [1,6,9,12,11,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393260⟩, step393261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327353 : Forces 13 101 13 [1,6,9,0,11,8,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327354 : Forces 13 101 13 [1,6,9,0,11,8,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232538 : Forces 13 101 12 [1,6,9,0,11,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327353⟩, step327354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232539 : Forces 13 101 12 [1,6,9,0,0,8,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232540 : Forces 13 101 12 [1,6,9,0,0,8,10,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152101 : Forces 13 101 11 [1,6,9,0,0,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232537⟩, step232538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232539⟩, step232540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232541 : Forces 13 101 12 [1,6,9,0,0,8,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step327355 : Forces 13 101 13 [1,6,9,11,0,8,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327356 : Forces 13 101 13 [1,6,9,11,12,8,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step327357 : Forces 13 101 13 [1,6,9,11,0,8,12,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step327358 : Forces 13 101 13 [1,6,9,11,0,8,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232542 : Forces 13 101 12 [1,6,9,11,0,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327356⟩, True.intro⟩, step327357⟩, True.intro⟩, True.intro⟩, step327358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327359 : Forces 13 101 13 [1,6,9,0,11,8,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step393262 : Forces 13 101 14 [1,6,9,12,11,8,0,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393263 : Forces 13 101 14 [1,6,9,12,11,8,13,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step393264 : Forces 13 101 14 [1,6,9,12,11,8,0,4,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327360 : Forces 13 101 13 [1,6,9,12,11,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393263⟩, True.intro⟩, True.intro⟩, step393264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327361 : Forces 13 101 13 [1,6,9,0,11,8,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327362 : Forces 13 101 13 [1,6,9,0,11,8,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232543 : Forces 13 101 12 [1,6,9,0,11,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327360⟩, True.intro⟩, True.intro⟩, step327361⟩, True.intro⟩, True.intro⟩, step327362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232544 : Forces 13 101 12 [1,6,9,0,0,8,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232545 : Forces 13 101 12 [1,6,9,0,0,8,0,4,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152102 : Forces 13 101 11 [1,6,9,0,0,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232542⟩, step232543⟩, True.intro⟩, step232544⟩, True.intro⟩, True.intro⟩, step232545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152103 : Forces 13 101 11 [1,6,9,0,0,8,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89407 : Forces 13 101 10 [1,6,9,0,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152099⟩, step152100⟩, True.intro⟩, step152101⟩, True.intro⟩, step152102⟩, step152103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152104 : Forces 13 101 11 [1,6,0,9,0,8,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step232546 : Forces 13 101 12 [1,6,10,9,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step232547 : Forces 13 101 12 [1,6,10,9,11,8,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step232548 : Forces 13 101 12 [1,6,10,9,0,8,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step327363 : Forces 13 101 13 [1,6,10,9,0,8,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step393265 : Forces 13 101 14 [1,6,10,9,12,8,0,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393266 : Forces 13 101 14 [1,6,10,9,12,8,13,4,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393267 : Forces 13 101 14 [1,6,10,9,12,8,0,4,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327364 : Forces 13 101 13 [1,6,10,9,12,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393266⟩, True.intro⟩, True.intro⟩, step393267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327365 : Forces 13 101 13 [1,6,10,9,0,8,12,4,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327366 : Forces 13 101 13 [1,6,10,9,0,8,0,4,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232549 : Forces 13 101 12 [1,6,10,9,0,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327364⟩, True.intro⟩, step327365⟩, True.intro⟩, True.intro⟩, step327366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232550 : Forces 13 101 12 [1,6,10,9,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152105 : Forces 13 101 11 [1,6,10,9,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232547⟩, True.intro⟩, step232548⟩, True.intro⟩, step232549⟩, step232550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232551 : Forces 13 101 12 [1,6,0,9,10,8,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step232552 : Forces 13 101 12 [1,6,11,9,10,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step232553 : Forces 13 101 12 [1,6,0,9,10,8,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step327367 : Forces 13 101 13 [1,6,0,9,10,8,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327368 : Forces 13 101 13 [1,6,12,9,10,8,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step327369 : Forces 13 101 13 [1,6,0,9,10,8,12,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327370 : Forces 13 101 13 [1,6,0,9,10,8,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232554 : Forces 13 101 12 [1,6,0,9,10,8,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327369⟩, True.intro⟩, True.intro⟩, step327370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327371 : Forces 13 101 13 [1,6,0,9,10,8,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327372 : Forces 13 101 13 [1,6,12,9,10,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step327373 : Forces 13 101 13 [1,6,0,9,10,8,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step327374 : Forces 13 101 13 [1,6,0,9,10,8,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232555 : Forces 13 101 12 [1,6,0,9,10,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327373⟩, True.intro⟩, step327374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152106 : Forces 13 101 11 [1,6,0,9,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232553⟩, True.intro⟩, step232554⟩, step232555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232556 : Forces 13 101 12 [1,6,0,9,0,8,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step232557 : Forces 13 101 12 [1,6,11,9,0,8,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step327375 : Forces 13 101 13 [1,6,0,9,11,8,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327376 : Forces 13 101 13 [1,6,12,9,11,8,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step393268 : Forces 13 101 14 [1,6,0,9,11,8,10,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393269 : Forces 13 101 14 [1,6,13,9,11,8,10,4,12,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step393270 : Forces 13 101 14 [1,6,0,9,11,8,10,4,12,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327377 : Forces 13 101 13 [1,6,0,9,11,8,10,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393271 : Forces 13 101 14 [1,6,0,9,11,8,10,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step393272 : Forces 13 101 14 [1,6,13,9,11,8,10,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step393273 : Forces 13 101 14 [1,6,0,9,11,8,10,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step327378 : Forces 13 101 13 [1,6,0,9,11,8,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step393271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232558 : Forces 13 101 12 [1,6,0,9,11,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327377⟩, step327378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327379 : Forces 13 101 13 [1,6,0,9,0,8,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327380 : Forces 13 101 13 [1,6,12,9,0,8,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step393274 : Forces 13 101 14 [1,6,0,9,12,8,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393275 : Forces 13 101 14 [1,6,13,9,12,8,10,4,11,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step393276 : Forces 13 101 14 [1,6,0,9,12,8,10,4,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327381 : Forces 13 101 13 [1,6,0,9,12,8,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327382 : Forces 13 101 13 [1,6,0,9,0,8,10,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232559 : Forces 13 101 12 [1,6,0,9,0,8,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327380⟩, True.intro⟩, step327381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232560 : Forces 13 101 12 [1,6,0,9,0,8,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152107 : Forces 13 101 11 [1,6,0,9,0,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232557⟩, True.intro⟩, step232558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232559⟩, step232560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232561 : Forces 13 101 12 [1,6,0,9,0,8,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327383 : Forces 13 101 13 [1,6,11,9,0,8,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327384 : Forces 13 101 13 [1,6,11,9,12,8,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step327385 : Forces 13 101 13 [1,6,11,9,0,8,12,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step327386 : Forces 13 101 13 [1,6,11,9,0,8,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232562 : Forces 13 101 12 [1,6,11,9,0,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327384⟩, True.intro⟩, step327385⟩, True.intro⟩, True.intro⟩, step327386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327387 : Forces 13 101 13 [1,6,0,9,11,8,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327388 : Forces 13 101 13 [1,6,12,9,11,8,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327389 : Forces 13 101 13 [1,6,0,9,11,8,12,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step327390 : Forces 13 101 13 [1,6,0,9,11,8,0,4,10,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step232563 : Forces 13 101 12 [1,6,0,9,11,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327389⟩, True.intro⟩, True.intro⟩, step327390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327391 : Forces 13 101 13 [1,6,0,9,0,8,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327392 : Forces 13 101 13 [1,6,12,9,0,8,11,4,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step393277 : Forces 13 101 14 [1,6,0,9,12,8,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393278 : Forces 13 101 14 [1,6,13,9,12,8,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step393279 : Forces 13 101 14 [1,6,0,9,12,8,11,4,10,13,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step327393 : Forces 13 101 13 [1,6,0,9,12,8,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327394 : Forces 13 101 13 [1,6,0,9,0,8,11,4,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232564 : Forces 13 101 12 [1,6,0,9,0,8,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327392⟩, True.intro⟩, step327393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232565 : Forces 13 101 12 [1,6,0,9,0,8,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152108 : Forces 13 101 11 [1,6,0,9,0,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232562⟩, True.intro⟩, step232563⟩, True.intro⟩, step232564⟩, True.intro⟩, True.intro⟩, step232565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232566 : Forces 13 101 12 [1,6,0,9,0,8,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327395 : Forces 13 101 13 [1,6,11,9,0,8,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step327396 : Forces 13 101 13 [1,6,11,9,12,8,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step327397 : Forces 13 101 13 [1,6,11,9,0,8,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step327398 : Forces 13 101 13 [1,6,11,9,0,8,0,4,12,10,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step232567 : Forces 13 101 12 [1,6,11,9,0,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327396⟩, True.intro⟩, step327397⟩, True.intro⟩, step327398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327399 : Forces 13 101 13 [1,6,0,9,11,8,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327400 : Forces 13 101 13 [1,6,12,9,11,8,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327401 : Forces 13 101 13 [1,6,0,9,11,8,12,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step327402 : Forces 13 101 13 [1,6,0,9,11,8,0,4,12,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step232568 : Forces 13 101 12 [1,6,0,9,11,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327401⟩, True.intro⟩, step327402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232569 : Forces 13 101 12 [1,6,0,9,0,8,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step232570 : Forces 13 101 12 [1,6,0,9,0,8,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152109 : Forces 13 101 11 [1,6,0,9,0,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step232566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232567⟩, True.intro⟩, step232568⟩, True.intro⟩, step232569⟩, True.intro⟩, step232570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89408 : Forces 13 101 10 [1,6,0,9,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152105⟩, True.intro⟩, step152106⟩, True.intro⟩, step152107⟩, True.intro⟩, step152108⟩, step152109⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
