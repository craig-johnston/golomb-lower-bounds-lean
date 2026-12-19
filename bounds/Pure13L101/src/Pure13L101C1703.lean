import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19342 : Forces 13 101 8 [1,0,0,0,0,0,0,4,6,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a689e5962882),(1,p 0x64c5249a279a4922082),(1,p 0xc52889e69638e1882)] ?_
  decide +kernel

theorem step89938 : Forces 13 101 10 [1,7,0,0,0,0,0,4,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step89939 : Forces 13 101 10 [1,7,9,0,0,0,0,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699e68a41842082102),(2,p 0x1e6962108),(1,p 0x294a)] ?_
  decide +kernel

theorem step89940 : Forces 13 101 10 [1,7,0,9,0,0,0,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699e31482c418820c2),(2,p 0xf34529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step233699 : Forces 13 101 12 [1,7,0,0,9,0,0,4,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step328771 : Forces 13 101 13 [1,7,11,0,9,0,0,4,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step394420 : Forces 13 101 14 [1,7,11,12,9,0,0,4,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step428374 : Forces 13 101 15 [1,7,11,12,9,13,0,4,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428375 : Forces 13 101 15 [1,7,11,12,9,13,14,4,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step428376 : Forces 13 101 15 [1,7,11,12,9,13,0,4,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step394421 : Forces 13 101 14 [1,7,11,12,9,13,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step428374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428375⟩, True.intro⟩, True.intro⟩, step428376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394422 : Forces 13 101 14 [1,7,11,12,9,0,13,4,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step394423 : Forces 13 101 14 [1,7,11,12,9,0,0,4,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328772 : Forces 13 101 13 [1,7,11,12,9,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step394420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394421⟩, step394422⟩, True.intro⟩, True.intro⟩, step394423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394424 : Forces 13 101 14 [1,7,11,0,9,12,0,4,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428377 : Forces 13 101 15 [1,7,11,13,9,12,0,4,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428378 : Forces 13 101 15 [1,7,11,13,9,12,14,4,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step428379 : Forces 13 101 15 [1,7,11,13,9,12,0,4,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step394425 : Forces 13 101 14 [1,7,11,13,9,12,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step428377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428378⟩, True.intro⟩, True.intro⟩, step428379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428380 : Forces 13 101 15 [1,7,11,0,9,12,13,4,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428381 : Forces 13 101 15 [1,7,11,14,9,12,13,4,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step428382 : Forces 13 101 15 [1,7,11,0,9,12,13,4,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step394426 : Forces 13 101 14 [1,7,11,0,9,12,13,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step428380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394427 : Forces 13 101 14 [1,7,11,0,9,12,0,4,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328773 : Forces 13 101 13 [1,7,11,0,9,12,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step394424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394425⟩, True.intro⟩, True.intro⟩, step394426⟩, True.intro⟩, True.intro⟩, step394427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394428 : Forces 13 101 14 [1,7,11,0,9,0,12,4,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394429 : Forces 13 101 14 [1,7,11,13,9,0,12,4,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step394430 : Forces 13 101 14 [1,7,11,0,9,13,12,4,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step394431 : Forces 13 101 14 [1,7,11,0,9,0,12,4,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328774 : Forces 13 101 13 [1,7,11,0,9,0,12,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step394428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394429⟩, True.intro⟩, step394430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328775 : Forces 13 101 13 [1,7,11,0,9,0,0,4,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step233700 : Forces 13 101 12 [1,7,11,0,9,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step328771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328772⟩, True.intro⟩, step328773⟩, step328774⟩, True.intro⟩, True.intro⟩, step328775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328776 : Forces 13 101 13 [1,7,0,11,9,0,0,4,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step328777 : Forces 13 101 13 [1,7,12,11,9,0,0,4,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step394432 : Forces 13 101 14 [1,7,0,11,9,12,0,4,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394433 : Forces 13 101 14 [1,7,13,11,9,12,0,4,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step428383 : Forces 13 101 15 [1,7,0,11,9,12,13,4,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428384 : Forces 13 101 15 [1,7,14,11,9,12,13,4,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step428385 : Forces 13 101 15 [1,7,0,11,9,12,13,4,6,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step394434 : Forces 13 101 14 [1,7,0,11,9,12,13,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step428383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394435 : Forces 13 101 14 [1,7,0,11,9,12,0,4,6,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step328778 : Forces 13 101 13 [1,7,0,11,9,12,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step394432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394434⟩, True.intro⟩, True.intro⟩, step394435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328779 : Forces 13 101 13 [1,7,0,11,9,0,12,4,6,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520628e4c9314398834518828c2),(435,p 0xc98a48c5205a8e4c831431882c518828c2),(1739,p 0x631818c6)] ?_
  decide +kernel

theorem step328780 : Forces 13 101 13 [1,7,0,11,9,0,0,4,6,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step233701 : Forces 13 101 12 [1,7,0,11,9,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step328776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328777⟩, True.intro⟩, True.intro⟩, step328778⟩, step328779⟩, True.intro⟩, True.intro⟩, step328780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328781 : Forces 13 101 13 [1,7,0,0,9,11,0,4,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step328782 : Forces 13 101 13 [1,7,12,0,9,11,0,4,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step394436 : Forces 13 101 14 [1,7,0,12,9,11,0,4,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394437 : Forces 13 101 14 [1,7,13,12,9,11,0,4,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step394438 : Forces 13 101 14 [1,7,0,12,9,11,13,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step394439 : Forces 13 101 14 [1,7,0,12,9,11,0,4,6,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step328783 : Forces 13 101 13 [1,7,0,12,9,11,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step394436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394438⟩, True.intro⟩, True.intro⟩, step394439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328784 : Forces 13 101 13 [1,7,0,0,9,11,12,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step328785 : Forces 13 101 13 [1,7,0,0,9,11,0,4,6,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step233702 : Forces 13 101 12 [1,7,0,0,9,11,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step328781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328782⟩, step328783⟩, True.intro⟩, True.intro⟩, step328784⟩, True.intro⟩, True.intro⟩, step328785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233703 : Forces 13 101 12 [1,7,0,0,9,0,11,4,6,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f34518828c2),(834,p 0x18c61218c6)] ?_
  decide +kernel

theorem step233704 : Forces 13 101 12 [1,7,0,0,9,0,0,4,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step152825 : Forces 13 101 11 [1,7,0,0,9,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step233699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233700⟩, step233701⟩, True.intro⟩, step233702⟩, step233703⟩, True.intro⟩, True.intro⟩, step233704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89941 : Forces 13 101 10 [1,7,0,0,9,0,0,4,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step152825
  decide +kernel

theorem step89942 : Forces 13 101 10 [1,7,0,0,0,9,0,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc44d2c418820c2),(1,p 0x739c59218c6),(1,p 0x59218c6)] ?_
  decide +kernel

theorem step89943 : Forces 13 101 10 [1,7,0,0,0,0,9,4,6,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x326292314818a3934cf2c518828c2),(213,p 0x326292314816a39344d2c418820c2),(1489,p 0x1a59218c6),(426,p 0x18c61218c6),(213,p 0x1218c6),(638,p 0x18c6)] ?_
  decide +kernel

theorem step89944 : Forces 13 101 10 [1,7,0,0,0,0,0,4,6,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step43246 : Forces 13 101 9 [1,7,0,0,0,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step89938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89939⟩, step89940⟩, step89941⟩, step89942⟩, step89943⟩, True.intro⟩, True.intro⟩, step89944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19343 : Forces 13 101 8 [1,7,0,0,0,0,0,4,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step43246
  decide +kernel

theorem step43247 : Forces 13 101 9 [1,0,7,0,0,0,0,4,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step233705 : Forces 13 101 12 [1,8,7,0,0,0,0,4,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step233706 : Forces 13 101 12 [1,8,7,11,0,0,0,4,6,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a4134cf18a40a51852882942),(555,p 0x64c52462904d33c62902946),(2222,p 0x79a294a)] ?_
  decide +kernel

theorem step328786 : Forces 13 101 13 [1,8,7,0,11,0,0,4,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step328787 : Forces 13 101 13 [1,8,7,12,11,0,0,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step394440 : Forces 13 101 14 [1,8,7,0,11,12,0,4,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428386 : Forces 13 101 15 [1,8,7,13,11,12,0,4,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428387 : Forces 13 101 15 [1,8,7,13,11,12,14,4,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step428388 : Forces 13 101 15 [1,8,7,13,11,12,0,4,6,14,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step394441 : Forces 13 101 14 [1,8,7,13,11,12,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step428386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428387⟩, True.intro⟩, True.intro⟩, step428388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394442 : Forces 13 101 14 [1,8,7,0,11,12,13,4,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step394443 : Forces 13 101 14 [1,8,7,0,11,12,0,4,6,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step328788 : Forces 13 101 13 [1,8,7,0,11,12,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step394440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394441⟩, True.intro⟩, True.intro⟩, step394442⟩, True.intro⟩, True.intro⟩, step394443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328789 : Forces 13 101 13 [1,8,7,0,11,0,12,4,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step328790 : Forces 13 101 13 [1,8,7,0,11,0,0,4,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233707 : Forces 13 101 12 [1,8,7,0,11,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step328786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328787⟩, True.intro⟩, step328788⟩, step328789⟩, True.intro⟩, True.intro⟩, step328790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233708 : Forces 13 101 12 [1,8,7,0,0,11,0,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61e68a41842082102),(2,p 0x1ce7162108)] ?_
  decide +kernel

theorem step233709 : Forces 13 101 12 [1,8,7,0,0,0,11,4,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step233710 : Forces 13 101 12 [1,8,7,0,0,0,0,4,6,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152826 : Forces 13 101 11 [1,8,7,0,0,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step233705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233706⟩, step233707⟩, step233708⟩, step233709⟩, True.intro⟩, True.intro⟩, step233710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89945 : Forces 13 101 10 [1,8,7,0,0,0,0,4,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step152826
  decide +kernel

theorem step43248 : Forces 13 101 9 [1,8,7,0,0,0,0,4,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89945
  decide +kernel

theorem step43249 : Forces 13 101 9 [1,0,7,8,0,0,0,4,6,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x3262923148329a6394818a3162882),(378,p 0x3262923148269a2314818a3162882),(531,p 0x32629231482699e314814a3122082),(75,p 0x44d14a50e1882),(1137,p 0x3cd14a50a1082)] ?_
  decide +kernel

theorem step43250 : Forces 13 101 9 [1,0,7,0,8,0,0,4,6,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x32629231482e992628f1883162882),(244,p 0x32629231482e992628d1883162882),(244,p 0x32629231482a992628d1883162882),(244,p 0x326292314826990628d1883162882),(244,p 0x18c60a1082),(853,p 0xa1082)] ?_
  decide +kernel

theorem step43251 : Forces 13 101 9 [1,0,7,0,0,8,0,4,6,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x32629231482649cc44d1883162882),(833,p 0x32629231482649cc44d1483122082),(1111,p 0xe738b10840a1082),(278,p 0xb10840a1082)] ?_
  decide +kernel

theorem step43252 : Forces 13 101 9 [1,0,7,0,0,0,8,4,6,0,3,2] [] Required := by
  refine priced 10004 [(695,p 0x326292314818a3934cf1883162882),(33,p 0x326292314818a39344f1483162882),(34,p 0x326292314816a39344d1483122082),(894,p 0x14a50f2c910830e1882),(198,p 0x14a50a1082)] ?_
  decide +kernel

theorem step43253 : Forces 13 101 9 [1,0,7,0,0,0,0,4,6,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step19344 : Forces 13 101 8 [1,0,7,0,0,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step43247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43248⟩, True.intro⟩, step43249⟩, step43250⟩, step43251⟩, step43252⟩, True.intro⟩, True.intro⟩, step43253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43254 : Forces 13 101 9 [1,0,0,7,0,0,0,4,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step233711 : Forces 13 101 12 [1,8,0,7,0,0,0,4,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step233712 : Forces 13 101 12 [1,8,11,7,0,0,0,4,6,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a4134cf18a40a51852882942),(555,p 0x64c52462904d33c62902946),(2222,p 0x79a294a)] ?_
  decide +kernel

theorem step328791 : Forces 13 101 13 [1,8,0,7,11,0,0,4,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step328792 : Forces 13 101 13 [1,8,12,7,11,0,0,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step394444 : Forces 13 101 14 [1,8,0,7,11,12,0,4,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428389 : Forces 13 101 15 [1,8,13,7,11,12,0,4,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428390 : Forces 13 101 15 [1,8,13,7,11,12,14,4,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step428391 : Forces 13 101 15 [1,8,13,7,11,12,0,4,6,14,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step394445 : Forces 13 101 14 [1,8,13,7,11,12,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step428389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428390⟩, True.intro⟩, True.intro⟩, step428391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394446 : Forces 13 101 14 [1,8,0,7,11,12,13,4,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step394447 : Forces 13 101 14 [1,8,0,7,11,12,0,4,6,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step328793 : Forces 13 101 13 [1,8,0,7,11,12,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step394444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394446⟩, True.intro⟩, True.intro⟩, step394447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328794 : Forces 13 101 13 [1,8,0,7,11,0,12,4,6,0,3,2] [] Required := by
  refine priced 10004 [(312,p 0xc98a48c520628e4c9314418834518828c2),(626,p 0xc98a48c520528e4c831431882c518828c2),(1249,p 0x631818c6)] ?_
  decide +kernel

theorem step328795 : Forces 13 101 13 [1,8,0,7,11,0,0,4,6,12,3,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step233713 : Forces 13 101 12 [1,8,0,7,11,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step328791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328792⟩, True.intro⟩, True.intro⟩, step328793⟩, step328794⟩, True.intro⟩, True.intro⟩, step328795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233714 : Forces 13 101 12 [1,8,0,7,0,11,0,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61e31482c418820c2),(2,p 0xe738529418c6)] ?_
  decide +kernel

theorem step233715 : Forces 13 101 12 [1,8,0,7,0,0,11,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099e31482c418820c2),(2,p 0x34529418c6)] ?_
  decide +kernel

theorem step233716 : Forces 13 101 12 [1,8,0,7,0,0,0,4,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step152827 : Forces 13 101 11 [1,8,0,7,0,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step233711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233712⟩, True.intro⟩, step233713⟩, step233714⟩, step233715⟩, True.intro⟩, True.intro⟩, step233716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89946 : Forces 13 101 10 [1,8,0,7,0,0,0,4,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step152827
  decide +kernel

theorem step43255 : Forces 13 101 9 [1,8,0,7,0,0,0,4,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89946
  decide +kernel

theorem step43256 : Forces 13 101 9 [1,0,8,7,0,0,0,4,6,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x3262923148329a6394818a3162882),(378,p 0x3262923148269a2314818a3162882),(531,p 0x32629231482699e314814a3122082),(75,p 0x44d14a50e1882),(1137,p 0x3cd14a50a1082)] ?_
  decide +kernel

theorem step43257 : Forces 13 101 9 [1,0,0,7,8,0,0,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step43258 : Forces 13 101 9 [1,0,0,7,0,8,0,4,6,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x32629231482649cc4472906962882),(371,p 0x32629231482649cc4462905922082),(370,p 0x32629231482649cc3c62905922082),(1111,p 0xe738529438a1082),(185,p 0xa1082)] ?_
  decide +kernel

theorem step43259 : Forces 13 101 9 [1,0,0,7,0,0,8,4,6,0,3,2] [] Required := by
  refine priced 10000 [(638,p 0x326292314818a3934c82906962882),(213,p 0x326292314816a3934472905922082),(213,p 0x731838a1082),(1596,p 0x38a1082)] ?_
  decide +kernel

theorem step43260 : Forces 13 101 9 [1,0,0,7,0,0,0,4,6,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step19345 : Forces 13 101 8 [1,0,0,7,0,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step43254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43255⟩, step43256⟩, True.intro⟩, step43257⟩, step43258⟩, step43259⟩, True.intro⟩, True.intro⟩, step43260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43261 : Forces 13 101 9 [1,0,0,0,7,0,0,4,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d320c51e5962882),(1,p 0x3262924d11cc51a4922082),(1,p 0x629444f18c51638e1882)] ?_
  decide +kernel

theorem step233717 : Forces 13 101 12 [1,8,0,0,7,0,0,4,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step328796 : Forces 13 101 13 [1,8,11,0,7,0,0,4,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step328797 : Forces 13 101 13 [1,8,11,12,7,0,0,4,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step328798 : Forces 13 101 13 [1,8,11,0,7,12,0,4,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step328799 : Forces 13 101 13 [1,8,11,0,7,0,12,4,6,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step328800 : Forces 13 101 13 [1,8,11,0,7,0,0,4,6,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x134c831478a41852082902),(1,p 0x1344731468841842082102),(1,p 0x113c63142908)] ?_
  decide +kernel

theorem step233718 : Forces 13 101 12 [1,8,11,0,7,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step328796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328797⟩, True.intro⟩, step328798⟩, step328799⟩, True.intro⟩, True.intro⟩, step328800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233719 : Forces 13 101 12 [1,8,0,11,7,0,0,4,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step328801 : Forces 13 101 13 [1,8,0,0,7,11,0,4,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step394448 : Forces 13 101 14 [1,8,12,0,7,11,0,4,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step394449 : Forces 13 101 14 [1,8,12,13,7,11,0,4,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step394450 : Forces 13 101 14 [1,8,12,0,7,11,13,4,6,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c78c41852082902)] ?_
  decide +kernel

theorem step394451 : Forces 13 101 14 [1,8,12,0,7,11,0,4,6,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328802 : Forces 13 101 13 [1,8,12,0,7,11,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step394448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394449⟩, True.intro⟩, True.intro⟩, step394450⟩, True.intro⟩, True.intro⟩, step394451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394452 : Forces 13 101 14 [1,8,0,12,7,11,0,4,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428392 : Forces 13 101 15 [1,8,13,12,7,11,0,4,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428393 : Forces 13 101 15 [1,8,13,12,7,11,14,4,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step428394 : Forces 13 101 15 [1,8,13,12,7,11,0,4,6,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step394453 : Forces 13 101 14 [1,8,13,12,7,11,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step428392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428393⟩, True.intro⟩, True.intro⟩, step428394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394454 : Forces 13 101 14 [1,8,0,12,7,11,13,4,6,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step394455 : Forces 13 101 14 [1,8,0,12,7,11,0,4,6,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328803 : Forces 13 101 13 [1,8,0,12,7,11,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step394452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394454⟩, True.intro⟩, True.intro⟩, step394455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328804 : Forces 13 101 13 [1,8,0,0,7,11,12,4,6,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x326292314818a38f34518828c2)] ?_
  decide +kernel

theorem step328805 : Forces 13 101 13 [1,8,0,0,7,11,0,4,6,12,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step233720 : Forces 13 101 12 [1,8,0,0,7,11,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step328801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328802⟩, step328803⟩, True.intro⟩, True.intro⟩, step328804⟩, True.intro⟩, True.intro⟩, step328805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233721 : Forces 13 101 12 [1,8,0,0,7,0,11,4,6,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step233722 : Forces 13 101 12 [1,8,0,0,7,0,0,4,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step152828 : Forces 13 101 11 [1,8,0,0,7,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step233717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233718⟩, step233719⟩, True.intro⟩, step233720⟩, step233721⟩, True.intro⟩, True.intro⟩, step233722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89947 : Forces 13 101 10 [1,8,0,0,7,0,0,4,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step152828
  decide +kernel

theorem step43262 : Forces 13 101 9 [1,8,0,0,7,0,0,4,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89947
  decide +kernel

theorem step43263 : Forces 13 101 9 [1,0,8,0,7,0,0,4,6,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x32629231482e992628f1883162882),(244,p 0x32629231482e992628d1883162882),(244,p 0x32629231482a992628d1883162882),(244,p 0x326292314826990628d1883162882),(244,p 0x18c60a1082),(853,p 0xa1082)] ?_
  decide +kernel

theorem step43264 : Forces 13 101 9 [1,0,0,8,7,0,0,4,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step43265 : Forces 13 101 9 [1,0,0,0,7,8,0,4,6,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x32629231482649cc24e51e6962882),(223,p 0x32629231482649cc24e51a6922082),(222,p 0x32629231482649cc20e51a6922082),(222,p 0x32629231482649cc20e51a5922082),(445,p 0x38a1082)] ?_
  decide +kernel

theorem step43266 : Forces 13 101 9 [1,0,0,0,7,0,8,4,6,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step43267 : Forces 13 101 9 [1,0,0,0,7,0,0,4,6,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step19346 : Forces 13 101 8 [1,0,0,0,7,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step43261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43262⟩, step43263⟩, step43264⟩, True.intro⟩, step43265⟩, step43266⟩, True.intro⟩, True.intro⟩, step43267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19347 : Forces 13 101 8 [1,0,0,0,0,7,0,4,6,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x64c52462904c939889a6922082),(555,p 0x64c52462904c939889a5922082),(1111,p 0x739c59238a1082),(556,p 0x59238a1082)] ?_
  decide +kernel

theorem step19348 : Forces 13 101 8 [1,0,0,0,0,0,7,4,6,0,3,2] [] Required := by
  refine priced 9998 [(263,p 0x64c52462903147269a26962882),(263,p 0x64c524629031472699e5962882),(263,p 0x64c524629031472689e5922082),(527,p 0x294a1e59248e1882),(395,p 0x1e59238a1082),(657,p 0x59238a1082)] ?_
  decide +kernel

theorem step19349 : Forces 13 101 8 [1,0,0,0,0,0,0,4,6,7,3,2] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step8802 : Forces 13 101 7 [1,0,0,0,0,0,0,4,6,0,3,2] [] Required := by
  refine splitGap ?_ step19342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19343⟩, step19344⟩, step19345⟩, step19346⟩, step19347⟩, step19348⟩, True.intro⟩, True.intro⟩, step19349⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
