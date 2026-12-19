import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94710 : Forces 13 101 10 [3,1,0,0,5,0,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step94711 : Forces 13 101 10 [3,1,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a523c63182108)] ?_
  decide +kernel

theorem step159026 : Forces 13 101 11 [3,1,0,9,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step159027 : Forces 13 101 11 [3,1,10,9,5,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step242941 : Forces 13 101 12 [3,1,0,9,5,10,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step242942 : Forces 13 101 12 [3,1,11,9,5,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step338644 : Forces 13 101 13 [3,1,0,9,5,10,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338645 : Forces 13 101 13 [3,1,12,9,5,10,11,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step338646 : Forces 13 101 13 [3,1,0,9,5,10,11,7,12,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step338647 : Forces 13 101 13 [3,1,0,9,5,10,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242943 : Forces 13 101 12 [3,1,0,9,5,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step338644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338646⟩, step338647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338648 : Forces 13 101 13 [3,1,0,9,5,10,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338649 : Forces 13 101 13 [3,1,12,9,5,10,0,7,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step338650 : Forces 13 101 13 [3,1,0,9,5,10,12,7,11,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step338651 : Forces 13 101 13 [3,1,0,9,5,10,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242944 : Forces 13 101 12 [3,1,0,9,5,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step338648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338650⟩, True.intro⟩, True.intro⟩, step338651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338652 : Forces 13 101 13 [3,1,0,9,5,10,0,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step338653 : Forces 13 101 13 [3,1,12,9,5,10,0,7,0,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step338654 : Forces 13 101 13 [3,1,0,9,5,10,12,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step338655 : Forces 13 101 13 [3,1,0,9,5,10,0,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step242945 : Forces 13 101 12 [3,1,0,9,5,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step338652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338654⟩, True.intro⟩, step338655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159028 : Forces 13 101 11 [3,1,0,9,5,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242943⟩, True.intro⟩, step242944⟩, step242945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242946 : Forces 13 101 12 [3,1,0,9,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242947 : Forces 13 101 12 [3,1,11,9,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step338656 : Forces 13 101 13 [3,1,0,9,5,11,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338657 : Forces 13 101 13 [3,1,12,9,5,11,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step398255 : Forces 13 101 14 [3,1,0,9,5,11,10,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398256 : Forces 13 101 14 [3,1,13,9,5,11,10,7,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step398257 : Forces 13 101 14 [3,1,0,9,5,11,10,7,12,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step338658 : Forces 13 101 13 [3,1,0,9,5,11,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step398255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398258 : Forces 13 101 14 [3,1,0,9,5,11,10,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step398259 : Forces 13 101 14 [3,1,13,9,5,11,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step398260 : Forces 13 101 14 [3,1,0,9,5,11,10,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step338659 : Forces 13 101 13 [3,1,0,9,5,11,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step398258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242948 : Forces 13 101 12 [3,1,0,9,5,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step338656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338658⟩, step338659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338660 : Forces 13 101 13 [3,1,0,9,5,0,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338661 : Forces 13 101 13 [3,1,12,9,5,0,10,7,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step338662 : Forces 13 101 13 [3,1,0,9,5,12,10,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step338663 : Forces 13 101 13 [3,1,0,9,5,0,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242949 : Forces 13 101 12 [3,1,0,9,5,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step338660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338661⟩, True.intro⟩, True.intro⟩, step338662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242950 : Forces 13 101 12 [3,1,0,9,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159029 : Forces 13 101 11 [3,1,0,9,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242947⟩, True.intro⟩, True.intro⟩, step242948⟩, True.intro⟩, True.intro⟩, step242949⟩, step242950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242951 : Forces 13 101 12 [3,1,0,9,5,0,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step242952 : Forces 13 101 12 [3,1,11,9,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step338664 : Forces 13 101 13 [3,1,0,9,5,11,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338665 : Forces 13 101 13 [3,1,12,9,5,11,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step398261 : Forces 13 101 14 [3,1,0,9,5,11,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398262 : Forces 13 101 14 [3,1,13,9,5,11,12,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step398263 : Forces 13 101 14 [3,1,0,9,5,11,12,7,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338666 : Forces 13 101 13 [3,1,0,9,5,11,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step398261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398264 : Forces 13 101 14 [3,1,0,9,5,11,0,7,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step398265 : Forces 13 101 14 [3,1,13,9,5,11,0,7,10,12,6,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step398266 : Forces 13 101 14 [3,1,0,9,5,11,13,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step338667 : Forces 13 101 13 [3,1,0,9,5,11,0,7,10,12,6,2] [] Required := by
  refine splitGap ?_ step398264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242953 : Forces 13 101 12 [3,1,0,9,5,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step338664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338666⟩, True.intro⟩, True.intro⟩, step338667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338668 : Forces 13 101 13 [3,1,0,9,5,0,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338669 : Forces 13 101 13 [3,1,12,9,5,0,11,7,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step338670 : Forces 13 101 13 [3,1,0,9,5,12,11,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step338671 : Forces 13 101 13 [3,1,0,9,5,0,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242954 : Forces 13 101 12 [3,1,0,9,5,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step338668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338669⟩, True.intro⟩, True.intro⟩, step338670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242955 : Forces 13 101 12 [3,1,0,9,5,0,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159030 : Forces 13 101 11 [3,1,0,9,5,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step242951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242952⟩, True.intro⟩, True.intro⟩, step242953⟩, step242954⟩, True.intro⟩, True.intro⟩, step242955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242956 : Forces 13 101 12 [3,1,0,9,5,0,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step242957 : Forces 13 101 12 [3,1,11,9,5,0,0,7,0,10,6,2] [] Required := by
  refine priced 18 [(1,p 0xc9894134c83143988),(1,p 0xc9294134473143188),(1,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step242958 : Forces 13 101 12 [3,1,0,9,5,11,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step242959 : Forces 13 101 12 [3,1,0,9,5,0,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step242960 : Forces 13 101 12 [3,1,0,9,5,0,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159031 : Forces 13 101 11 [3,1,0,9,5,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step242956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242957⟩, True.intro⟩, True.intro⟩, step242958⟩, step242959⟩, True.intro⟩, step242960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94712 : Forces 13 101 10 [3,1,0,9,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step159026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159027⟩, True.intro⟩, True.intro⟩, step159028⟩, step159029⟩, True.intro⟩, step159030⟩, step159031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159032 : Forces 13 101 11 [3,1,0,0,5,9,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step159033 : Forces 13 101 11 [3,1,10,0,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step242961 : Forces 13 101 12 [3,1,0,10,5,9,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step242962 : Forces 13 101 12 [3,1,11,10,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step338672 : Forces 13 101 13 [3,1,0,10,5,9,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338673 : Forces 13 101 13 [3,1,12,10,5,9,11,7,0,0,6,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step338674 : Forces 13 101 13 [3,1,0,10,5,9,11,7,12,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step338675 : Forces 13 101 13 [3,1,0,10,5,9,11,7,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242963 : Forces 13 101 12 [3,1,0,10,5,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step338672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338674⟩, step338675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338676 : Forces 13 101 13 [3,1,0,10,5,9,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338677 : Forces 13 101 13 [3,1,12,10,5,9,0,7,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step338678 : Forces 13 101 13 [3,1,0,10,5,9,12,7,11,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step338679 : Forces 13 101 13 [3,1,0,10,5,9,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242964 : Forces 13 101 12 [3,1,0,10,5,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step338676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338678⟩, True.intro⟩, True.intro⟩, step338679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338680 : Forces 13 101 13 [3,1,0,10,5,9,0,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step338681 : Forces 13 101 13 [3,1,12,10,5,9,0,7,0,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step338682 : Forces 13 101 13 [3,1,0,10,5,9,12,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step338683 : Forces 13 101 13 [3,1,0,10,5,9,0,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step242965 : Forces 13 101 12 [3,1,0,10,5,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step338680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338682⟩, True.intro⟩, step338683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159034 : Forces 13 101 11 [3,1,0,10,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242963⟩, True.intro⟩, step242964⟩, step242965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242966 : Forces 13 101 12 [3,1,0,0,5,9,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242967 : Forces 13 101 12 [3,1,11,0,5,9,10,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step338684 : Forces 13 101 13 [3,1,0,11,5,9,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338685 : Forces 13 101 13 [3,1,12,11,5,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step338686 : Forces 13 101 13 [3,1,0,11,5,9,10,7,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step398267 : Forces 13 101 14 [3,1,0,11,5,9,10,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step398268 : Forces 13 101 14 [3,1,13,11,5,9,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step398269 : Forces 13 101 14 [3,1,0,11,5,9,10,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step338687 : Forces 13 101 13 [3,1,0,11,5,9,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step398267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242968 : Forces 13 101 12 [3,1,0,11,5,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step338684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338686⟩, step338687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338688 : Forces 13 101 13 [3,1,0,0,5,9,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338689 : Forces 13 101 13 [3,1,12,0,5,9,10,7,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step338690 : Forces 13 101 13 [3,1,0,12,5,9,10,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step338691 : Forces 13 101 13 [3,1,0,0,5,9,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242969 : Forces 13 101 12 [3,1,0,0,5,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step338688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338689⟩, step338690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242970 : Forces 13 101 12 [3,1,0,0,5,9,10,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step159035 : Forces 13 101 11 [3,1,0,0,5,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242967⟩, step242968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242969⟩, step242970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242971 : Forces 13 101 12 [3,1,0,0,5,9,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step242972 : Forces 13 101 12 [3,1,11,0,5,9,0,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step338692 : Forces 13 101 13 [3,1,0,11,5,9,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338693 : Forces 13 101 13 [3,1,12,11,5,9,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step398270 : Forces 13 101 14 [3,1,0,11,5,9,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398271 : Forces 13 101 14 [3,1,13,11,5,9,12,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step398272 : Forces 13 101 14 [3,1,0,11,5,9,12,7,10,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step338694 : Forces 13 101 13 [3,1,0,11,5,9,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step398270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398273 : Forces 13 101 14 [3,1,0,11,5,9,0,7,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step398274 : Forces 13 101 14 [3,1,13,11,5,9,0,7,10,12,6,2] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step398275 : Forces 13 101 14 [3,1,0,11,5,9,13,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step338695 : Forces 13 101 13 [3,1,0,11,5,9,0,7,10,12,6,2] [] Required := by
  refine splitGap ?_ step398273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242973 : Forces 13 101 12 [3,1,0,11,5,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step338692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338694⟩, True.intro⟩, True.intro⟩, step338695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338696 : Forces 13 101 13 [3,1,0,0,5,9,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443527 : Forces 13 101 16 [3,1,12,0,5,9,11,7,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443528 : Forces 13 101 16 [3,1,12,15,5,9,11,7,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step443529 : Forces 13 101 16 [3,1,12,0,5,9,11,7,10,15,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step429934 : Forces 13 101 15 [3,1,12,0,5,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step443527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398276 : Forces 13 101 14 [3,1,12,0,5,9,11,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step429934
  decide +kernel

theorem step338697 : Forces 13 101 13 [3,1,12,0,5,9,11,7,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step398276
  decide +kernel

theorem step338698 : Forces 13 101 13 [3,1,0,12,5,9,11,7,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step338699 : Forces 13 101 13 [3,1,0,0,5,9,11,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242974 : Forces 13 101 12 [3,1,0,0,5,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step338696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338697⟩, step338698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242975 : Forces 13 101 12 [3,1,0,0,5,9,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159036 : Forces 13 101 11 [3,1,0,0,5,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step242971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242972⟩, step242973⟩, True.intro⟩, True.intro⟩, step242974⟩, True.intro⟩, True.intro⟩, step242975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242976 : Forces 13 101 12 [3,1,0,0,5,9,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step242977 : Forces 13 101 12 [3,1,11,0,5,9,0,7,0,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x264a504473982908),(1,p 0x992940739c2908)] ?_
  decide +kernel

theorem step242978 : Forces 13 101 12 [3,1,0,11,5,9,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step242979 : Forces 13 101 12 [3,1,0,0,5,9,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step242980 : Forces 13 101 12 [3,1,0,0,5,9,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159037 : Forces 13 101 11 [3,1,0,0,5,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step242976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242977⟩, step242978⟩, True.intro⟩, True.intro⟩, step242979⟩, True.intro⟩, step242980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94713 : Forces 13 101 10 [3,1,0,0,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step159032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159033⟩, step159034⟩, True.intro⟩, True.intro⟩, step159035⟩, True.intro⟩, step159036⟩, step159037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159038 : Forces 13 101 11 [3,1,0,0,5,0,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step338700 : Forces 13 101 13 [3,1,10,0,5,0,9,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step338701 : Forces 13 101 13 [3,1,10,12,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step338702 : Forces 13 101 13 [3,1,10,0,5,12,9,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step398277 : Forces 13 101 14 [3,1,10,0,5,0,9,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step398278 : Forces 13 101 14 [3,1,10,13,5,0,9,7,12,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step443530 : Forces 13 101 16 [3,1,10,0,5,13,9,7,12,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443531 : Forces 13 101 16 [3,1,10,15,5,13,9,7,12,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step443532 : Forces 13 101 16 [3,1,10,0,5,13,9,7,12,15,6,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step429935 : Forces 13 101 15 [3,1,10,0,5,13,9,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step443530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398279 : Forces 13 101 14 [3,1,10,0,5,13,9,7,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step429935
  decide +kernel

theorem step398280 : Forces 13 101 14 [3,1,10,0,5,0,9,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step338703 : Forces 13 101 13 [3,1,10,0,5,0,9,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step398277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398278⟩, True.intro⟩, step398279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398281 : Forces 13 101 14 [3,1,10,0,5,0,9,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step398282 : Forces 13 101 14 [3,1,10,13,5,0,9,7,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step398283 : Forces 13 101 14 [3,1,10,0,5,13,9,7,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step398284 : Forces 13 101 14 [3,1,10,0,5,0,9,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step338704 : Forces 13 101 13 [3,1,10,0,5,0,9,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step398281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398282⟩, True.intro⟩, step398283⟩, True.intro⟩, True.intro⟩, step398284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242981 : Forces 13 101 12 [3,1,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step338700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step338701⟩, True.intro⟩, step338702⟩, True.intro⟩, True.intro⟩, step338703⟩, step338704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159039 : Forces 13 101 11 [3,1,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step242981
  decide +kernel

theorem step242982 : Forces 13 101 12 [3,1,0,10,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242983 : Forces 13 101 12 [3,1,11,10,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step242984 : Forces 13 101 12 [3,1,0,10,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step338705 : Forces 13 101 13 [3,1,0,10,5,0,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338706 : Forces 13 101 13 [3,1,12,10,5,0,9,7,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step338707 : Forces 13 101 13 [3,1,0,10,5,12,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338708 : Forces 13 101 13 [3,1,0,10,5,0,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242985 : Forces 13 101 12 [3,1,0,10,5,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step338705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338706⟩, True.intro⟩, True.intro⟩, step338707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338709 : Forces 13 101 13 [3,1,0,10,5,0,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338710 : Forces 13 101 13 [3,1,12,10,5,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step338711 : Forces 13 101 13 [3,1,0,10,5,12,9,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338712 : Forces 13 101 13 [3,1,0,10,5,0,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step242986 : Forces 13 101 12 [3,1,0,10,5,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step338709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338710⟩, True.intro⟩, True.intro⟩, step338711⟩, True.intro⟩, True.intro⟩, step338712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159040 : Forces 13 101 11 [3,1,0,10,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242983⟩, True.intro⟩, True.intro⟩, step242984⟩, True.intro⟩, True.intro⟩, step242985⟩, step242986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242987 : Forces 13 101 12 [3,1,0,0,5,10,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242988 : Forces 13 101 12 [3,1,11,0,5,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step242989 : Forces 13 101 12 [3,1,0,11,5,10,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step338713 : Forces 13 101 13 [3,1,0,0,5,10,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338714 : Forces 13 101 13 [3,1,12,0,5,10,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step338715 : Forces 13 101 13 [3,1,0,12,5,10,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338716 : Forces 13 101 13 [3,1,0,0,5,10,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242990 : Forces 13 101 12 [3,1,0,0,5,10,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step338713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338714⟩, step338715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242991 : Forces 13 101 12 [3,1,0,0,5,10,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step159041 : Forces 13 101 11 [3,1,0,0,5,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242988⟩, step242989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242990⟩, step242991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242992 : Forces 13 101 12 [3,1,0,0,5,0,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step398285 : Forces 13 101 14 [3,1,11,0,5,0,9,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429936 : Forces 13 101 15 [3,1,11,13,5,0,9,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step429937 : Forces 13 101 15 [3,1,11,13,5,14,9,7,10,0,6,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step429938 : Forces 13 101 15 [3,1,11,13,5,0,9,7,10,14,6,2] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step398286 : Forces 13 101 14 [3,1,11,13,5,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step429936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429939 : Forces 13 101 15 [3,1,11,0,5,13,9,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429940 : Forces 13 101 15 [3,1,11,14,5,13,9,7,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step429941 : Forces 13 101 15 [3,1,11,0,5,13,9,7,10,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step398287 : Forces 13 101 14 [3,1,11,0,5,13,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step429939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429942 : Forces 13 101 15 [3,1,11,0,5,0,9,7,10,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step429943 : Forces 13 101 15 [3,1,11,14,5,0,9,7,10,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step429944 : Forces 13 101 15 [3,1,11,0,5,14,9,7,10,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step398288 : Forces 13 101 14 [3,1,11,0,5,0,9,7,10,13,6,2] [] Required := by
  refine splitGap ?_ step429942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429943⟩, True.intro⟩, step429944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338717 : Forces 13 101 13 [3,1,11,0,5,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step398285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398286⟩, True.intro⟩, step398287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242993 : Forces 13 101 12 [3,1,11,0,5,0,9,7,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step338717
  decide +kernel

theorem step242994 : Forces 13 101 12 [3,1,0,11,5,0,9,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step242995 : Forces 13 101 12 [3,1,0,0,5,11,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step242996 : Forces 13 101 12 [3,1,0,0,5,0,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159042 : Forces 13 101 11 [3,1,0,0,5,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step242992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242993⟩, step242994⟩, True.intro⟩, step242995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159043 : Forces 13 101 11 [3,1,0,0,5,0,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step94714 : Forces 13 101 10 [3,1,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step159038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159039⟩, step159040⟩, True.intro⟩, step159041⟩, True.intro⟩, True.intro⟩, step159042⟩, step159043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159044 : Forces 13 101 11 [3,1,0,0,5,0,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step338718 : Forces 13 101 13 [3,1,10,0,5,0,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step338719 : Forces 13 101 13 [3,1,10,12,5,0,0,7,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step338720 : Forces 13 101 13 [3,1,10,0,5,12,0,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step398289 : Forces 13 101 14 [3,1,10,0,5,0,12,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step398290 : Forces 13 101 14 [3,1,10,13,5,0,12,7,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step443533 : Forces 13 101 16 [3,1,10,0,5,13,12,7,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443534 : Forces 13 101 16 [3,1,10,15,5,13,12,7,9,0,6,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step443535 : Forces 13 101 16 [3,1,10,0,5,13,12,7,9,15,6,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step429945 : Forces 13 101 15 [3,1,10,0,5,13,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step443533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398291 : Forces 13 101 14 [3,1,10,0,5,13,12,7,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step429945
  decide +kernel

theorem step398292 : Forces 13 101 14 [3,1,10,0,5,0,12,7,9,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338721 : Forces 13 101 13 [3,1,10,0,5,0,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step398289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398290⟩, True.intro⟩, step398291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338722 : Forces 13 101 13 [3,1,10,0,5,0,0,7,9,12,6,2] [] Required := by
  refine priced 2 [(1,p 0x113463142908)] ?_
  decide +kernel

theorem step242997 : Forces 13 101 12 [3,1,10,0,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step338718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step338719⟩, True.intro⟩, step338720⟩, step338721⟩, True.intro⟩, True.intro⟩, step338722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159045 : Forces 13 101 11 [3,1,10,0,5,0,0,7,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step242997
  decide +kernel

theorem step242998 : Forces 13 101 12 [3,1,0,10,5,0,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step242999 : Forces 13 101 12 [3,1,11,10,5,0,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step243000 : Forces 13 101 12 [3,1,0,10,5,11,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step338723 : Forces 13 101 13 [3,1,0,10,5,0,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338724 : Forces 13 101 13 [3,1,12,10,5,0,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338725 : Forces 13 101 13 [3,1,0,10,5,12,11,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338726 : Forces 13 101 13 [3,1,0,10,5,0,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step243001 : Forces 13 101 12 [3,1,0,10,5,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step338723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338724⟩, True.intro⟩, True.intro⟩, step338725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243002 : Forces 13 101 12 [3,1,0,10,5,0,0,7,9,11,6,2] [] Required := by
  refine priced 10000 [(741,p 0x154c831439882c518828c2),(370,p 0x1344831431882c518828c2)] ?_
  decide +kernel

theorem step159046 : Forces 13 101 11 [3,1,0,10,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step242998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242999⟩, True.intro⟩, True.intro⟩, step243000⟩, step243001⟩, True.intro⟩, True.intro⟩, step243002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243003 : Forces 13 101 12 [3,1,0,0,5,10,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243004 : Forces 13 101 12 [3,1,11,0,5,10,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step243005 : Forces 13 101 12 [3,1,0,11,5,10,0,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step338727 : Forces 13 101 13 [3,1,0,0,5,10,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338728 : Forces 13 101 13 [3,1,12,0,5,10,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338729 : Forces 13 101 13 [3,1,0,12,5,10,11,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338730 : Forces 13 101 13 [3,1,0,0,5,10,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step243006 : Forces 13 101 12 [3,1,0,0,5,10,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step338727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338728⟩, step338729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338731 : Forces 13 101 13 [3,1,0,0,5,10,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step338732 : Forces 13 101 13 [3,1,12,0,5,10,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338733 : Forces 13 101 13 [3,1,0,12,5,10,0,7,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step338734 : Forces 13 101 13 [3,1,0,0,5,10,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step243007 : Forces 13 101 12 [3,1,0,0,5,10,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step338731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338732⟩, step338733⟩, True.intro⟩, True.intro⟩, step338734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159047 : Forces 13 101 11 [3,1,0,0,5,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step243003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243004⟩, step243005⟩, True.intro⟩, True.intro⟩, step243006⟩, True.intro⟩, True.intro⟩, step243007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243008 : Forces 13 101 12 [3,1,0,0,5,0,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step398293 : Forces 13 101 14 [3,1,11,0,5,0,10,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429946 : Forces 13 101 15 [3,1,11,13,5,0,10,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step429947 : Forces 13 101 15 [3,1,11,13,5,14,10,7,9,0,6,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step429948 : Forces 13 101 15 [3,1,11,13,5,0,10,7,9,14,6,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step398294 : Forces 13 101 14 [3,1,11,13,5,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step429946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429949 : Forces 13 101 15 [3,1,11,0,5,13,10,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429950 : Forces 13 101 15 [3,1,11,14,5,13,10,7,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step429951 : Forces 13 101 15 [3,1,11,0,5,13,10,7,9,14,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step398295 : Forces 13 101 14 [3,1,11,0,5,13,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step429949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429952 : Forces 13 101 15 [3,1,11,0,5,0,10,7,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step429953 : Forces 13 101 15 [3,1,11,14,5,0,10,7,9,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step429954 : Forces 13 101 15 [3,1,11,0,5,14,10,7,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step398296 : Forces 13 101 14 [3,1,11,0,5,0,10,7,9,13,6,2] [] Required := by
  refine splitGap ?_ step429952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429953⟩, True.intro⟩, step429954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338735 : Forces 13 101 13 [3,1,11,0,5,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step398293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398294⟩, True.intro⟩, step398295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243009 : Forces 13 101 12 [3,1,11,0,5,0,10,7,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step338735
  decide +kernel

theorem step243010 : Forces 13 101 12 [3,1,0,11,5,0,10,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step243011 : Forces 13 101 12 [3,1,0,0,5,11,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243012 : Forces 13 101 12 [3,1,0,0,5,0,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159048 : Forces 13 101 11 [3,1,0,0,5,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step243008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243009⟩, step243010⟩, True.intro⟩, step243011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159049 : Forces 13 101 11 [3,1,0,0,5,0,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step94715 : Forces 13 101 10 [3,1,0,0,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step159044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159045⟩, step159046⟩, True.intro⟩, step159047⟩, step159048⟩, True.intro⟩, True.intro⟩, step159049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159050 : Forces 13 101 11 [3,1,0,0,5,0,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step159051 : Forces 13 101 11 [3,1,10,0,5,0,0,7,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step159052 : Forces 13 101 11 [3,1,0,10,5,0,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step159053 : Forces 13 101 11 [3,1,0,0,5,10,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step159054 : Forces 13 101 11 [3,1,0,0,5,0,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step159055 : Forces 13 101 11 [3,1,0,0,5,0,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step94716 : Forces 13 101 10 [3,1,0,0,5,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step159050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159051⟩, step159052⟩, True.intro⟩, step159053⟩, step159054⟩, True.intro⟩, step159055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46175 : Forces 13 101 9 [3,1,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step94710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94711⟩, step94712⟩, True.intro⟩, step94713⟩, step94714⟩, True.intro⟩, step94715⟩, step94716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20288 : Forces 13 101 8 [3,1,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46175
  decide +kernel

theorem step94717 : Forces 13 101 10 [3,1,0,0,5,0,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step94718 : Forces 13 101 10 [3,1,9,0,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629255344731468a41852082902),(2,p 0xa52889e318c),(1,p 0x89e318c)] ?_
  decide +kernel

end Pure13L101
