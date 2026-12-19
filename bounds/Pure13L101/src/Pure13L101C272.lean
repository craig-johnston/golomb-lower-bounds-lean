import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11665 : Forces 13 101 8 [1,4,0,0,2,6,0,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step11666 : Forces 13 101 8 [1,4,7,0,2,6,0,0,0,0,0,3] [] Required := by
  refine priced 5001 [(194,p 0xcb2cb2a92730839468c41862083102),(243,p 0xcb2cae990730839468c41862082902),(97,p 0x32baa89e39cc),(631,p 0x32aa689e39cc),(97,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step11667 : Forces 13 101 8 [1,4,0,7,2,6,0,0,0,0,0,3] [] Required := by
  refine priced 9997 [(833,p 0xcb2cb2a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step11668 : Forces 13 101 8 [1,4,0,0,2,6,7,0,0,0,0,3] [] Required := by
  refine priced 10005 [(417,p 0xcb2cb25a0e29061282913c718838c2),(416,p 0x32caa990838d1c318818c2),(834,p 0x32caa990838b1c318818c2),(416,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step11669 : Forces 13 101 8 [1,4,0,0,2,6,0,7,0,0,0,3] [] Required := by
  refine priced 10003 [(667,p 0xcb2c98941524e612728f34618830c2),(666,p 0xcb2a9294111ce60e728b1c318818c2),(667,p 0x2e5294),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step11670 : Forces 13 101 8 [1,4,0,0,2,6,0,0,7,0,0,3] [] Required := by
  refine priced 10003 [(333,p 0xcb2629265528e612728f34618830c2),(334,p 0xcb2629265524e612728f34618830c2),(333,p 0xcb25a924d11ce60e728b1c318818c2),(333,p 0xcb252924cf1ce60e728b1c318818c2),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step56659 : Forces 13 101 10 [1,4,0,0,2,6,0,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step56660 : Forces 13 101 10 [1,4,9,0,2,6,0,0,0,7,0,3] [] Required := by
  refine priced 9998 [(204,p 0x64c5a8cb2b94730a39478e41862083102),(476,p 0x64c5a8cb2990730839478c41862083102),(476,p 0x64c5a8aa688e73073942908),(1225,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step56661 : Forces 13 101 10 [1,4,0,9,2,6,0,0,0,7,0,3] [] Required := by
  refine priced 10002 [(250,p 0x64c5a8cb2a94730939441c83c718838c2),(83,p 0x64c5a8cb2992730839441c834618830c2),(500,p 0x64c5a8cb2992730839439c82c518828c2),(84,p 0x64c5a8caa990730839439c82c518828c2)] ?_
  decide +kernel

theorem step56662 : Forces 13 101 10 [1,4,0,0,2,6,9,0,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(83,p 0x64c5a8caa4a0e210610828f34618830c2),(500,p 0x19316a2a990838b1c318818c2),(417,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step56663 : Forces 13 101 10 [1,4,0,0,2,6,0,9,0,7,0,3] [] Required := by
  refine priced 10003 [(667,p 0x64c5a8c98941524e612728f34618830c2),(666,p 0x64c5a8a9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step56664 : Forces 13 101 10 [1,4,0,0,2,6,0,0,9,7,0,3] [] Required := by
  refine priced 10002 [(513,p 0x64c5a862d265524e612728f34618830c2),(769,p 0x64c5a85ad25511ce60e728d1c318818c2),(256,p 0x3262d44cf1ce60e728b1c318818c2),(257,p 0x19316a2278e730b1c318818c2)] ?_
  decide +kernel

theorem step108814 : Forces 13 101 11 [1,4,0,0,2,6,0,0,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step108815 : Forces 13 101 11 [1,4,10,0,2,6,0,0,0,7,9,3] [] Required := by
  refine priced 9999 [(588,p 0xcb2a92730939478c41862083102),(1177,p 0xaa278e73073942908)] ?_
  decide +kernel

theorem step108816 : Forces 13 101 11 [1,4,0,10,2,6,0,0,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108817 : Forces 13 101 11 [1,4,0,0,2,6,10,0,0,7,9,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step175464 : Forces 13 101 12 [1,4,0,0,2,6,0,10,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step175465 : Forces 13 101 12 [1,4,11,0,2,6,0,10,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step175466 : Forces 13 101 12 [1,4,0,11,2,6,0,10,0,7,9,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step175467 : Forces 13 101 12 [1,4,0,0,2,6,11,10,0,7,9,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step353743 : Forces 13 101 14 [1,4,0,0,2,6,0,10,11,7,9,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353744 : Forces 13 101 14 [1,4,13,0,2,6,0,10,11,7,9,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step353745 : Forces 13 101 14 [1,4,0,13,2,6,0,10,11,7,9,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step353746 : Forces 13 101 14 [1,4,0,0,2,6,13,10,11,7,9,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step263516 : Forces 13 101 13 [1,4,0,0,2,6,0,10,11,7,9,3] [] Required := by
  refine splitGap ?_ step353743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353744⟩, step353745⟩, True.intro⟩, True.intro⟩, step353746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175468 : Forces 13 101 12 [1,4,0,0,2,6,0,10,11,7,9,3] [] Required := by
  refine advance 10 12 ?_ step263516
  decide +kernel

theorem step108818 : Forces 13 101 11 [1,4,0,0,2,6,0,10,0,7,9,3] [] Required := by
  refine splitGap ?_ step175464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175465⟩, step175466⟩, True.intro⟩, True.intro⟩, step175467⟩, True.intro⟩, step175468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108819 : Forces 13 101 11 [1,4,0,0,2,6,0,0,10,7,9,3] [] Required := by
  refine priced 10005 [(556,p 0x65524e612728f34618830c2),(555,p 0x4d11ce60e728d1c318818c2),(556,p 0x4cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step56665 : Forces 13 101 10 [1,4,0,0,2,6,0,0,0,7,9,3] [] Required := by
  refine splitGap ?_ step108814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108815⟩, step108816⟩, True.intro⟩, True.intro⟩, step108817⟩, step108818⟩, step108819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25726 : Forces 13 101 9 [1,4,0,0,2,6,0,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step56659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56660⟩, step56661⟩, True.intro⟩, True.intro⟩, step56662⟩, step56663⟩, step56664⟩, True.intro⟩, step56665⟩, True.intro⟩
  decide +kernel

theorem step11671 : Forces 13 101 8 [1,4,0,0,2,6,0,0,0,7,0,3] [] Required := by
  refine advance 4 6 ?_ step25726
  decide +kernel

theorem step56666 : Forces 13 101 10 [1,4,0,0,2,6,0,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step56667 : Forces 13 101 10 [1,4,9,0,2,6,0,0,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x32cae990730839478c41862083102),(3846,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step56668 : Forces 13 101 10 [1,4,0,9,2,6,0,0,0,0,7,3] [] Required := by
  refine priced 9997 [(392,p 0x32cb2992730839441c834618830c2),(392,p 0x32cae990730739439c834518828c2),(196,p 0x32ca6890730739439c82c418820c2),(1961,p 0x2a9a239ce),(196,p 0x294a2239ce)] ?_
  decide +kernel

theorem step56669 : Forces 13 101 10 [1,4,0,0,2,6,9,0,0,0,7,3] [] Required := by
  refine priced 10000 [(357,p 0x32cb2520e25061282913c618830c2),(1072,p 0xcaa990838d1c318818c2),(714,p 0xca6990838b1c318818c2),(1071,p 0x4a52)] ?_
  decide +kernel

theorem step175469 : Forces 13 101 12 [1,4,0,0,2,6,0,9,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step175470 : Forces 13 101 12 [1,4,11,0,2,6,0,9,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0992730939478c41862083102),(1539,p 0x5494a439ce),(769,p 0xa52839ce)] ?_
  decide +kernel

theorem step175471 : Forces 13 101 12 [1,4,0,11,2,6,0,9,0,0,7,3] [] Required := by
  refine priced 9997 [(500,p 0x1964c4a0a92730939441c834618830c2),(333,p 0x1964c4a0990730839439c834618830c2),(1000,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step175472 : Forces 13 101 12 [1,4,0,0,2,6,11,9,0,0,7,3] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x32a92940d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step263517 : Forces 13 101 13 [1,4,0,0,2,6,0,9,11,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step263518 : Forces 13 101 13 [1,4,12,0,2,6,0,9,11,0,7,3] [] Required := by
  refine priced 9997 [(714,p 0xc98a48c520a92730939488c41862083102),(1429,p 0xa52839ce)] ?_
  decide +kernel

theorem step263519 : Forces 13 101 13 [1,4,0,12,2,6,0,9,11,0,7,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step263520 : Forces 13 101 13 [1,4,0,0,2,6,12,9,11,0,7,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step353747 : Forces 13 101 14 [1,4,0,0,2,6,0,9,11,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353748 : Forces 13 101 14 [1,4,13,0,2,6,0,9,11,12,7,3] [] Required := by
  refine priced 13 [(1,p 0xa92730939478c41862083102)] ?_
  decide +kernel

theorem step353749 : Forces 13 101 14 [1,4,0,13,2,6,0,9,11,12,7,3] [] Required := by
  refine priced 10002 [(222,p 0xa92730939441c834618830c2),(445,p 0xa92730939441c834618828c2),(222,p 0x990730839441c834618828c2)] ?_
  decide +kernel

theorem step353750 : Forces 13 101 14 [1,4,0,0,2,6,13,9,11,12,7,3] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step263521 : Forces 13 101 13 [1,4,0,0,2,6,0,9,11,12,7,3] [] Required := by
  refine splitGap ?_ step353747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353748⟩, step353749⟩, True.intro⟩, True.intro⟩, step353750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175473 : Forces 13 101 12 [1,4,0,0,2,6,0,9,11,0,7,3] [] Required := by
  refine splitGap ?_ step263517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263518⟩, step263519⟩, True.intro⟩, True.intro⟩, step263520⟩, True.intro⟩, True.intro⟩, step263521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263522 : Forces 13 101 13 [1,4,0,0,2,6,0,9,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step353751 : Forces 13 101 14 [1,4,12,0,2,6,0,9,0,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step353752 : Forces 13 101 14 [1,4,12,13,2,6,0,9,0,11,7,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step353753 : Forces 13 101 14 [1,4,12,0,2,6,13,9,0,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step406195 : Forces 13 101 15 [1,4,12,0,2,6,0,9,13,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406196 : Forces 13 101 15 [1,4,12,14,2,6,0,9,13,11,7,3] [] Required := by
  refine collision 2 6 8 12 34 ?_
  decide +kernel

theorem step406197 : Forces 13 101 15 [1,4,12,0,2,6,14,9,13,11,7,3] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step353754 : Forces 13 101 14 [1,4,12,0,2,6,0,9,13,11,7,3] [] Required := by
  refine splitGap ?_ step406195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406196⟩, True.intro⟩, True.intro⟩, step406197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263523 : Forces 13 101 13 [1,4,12,0,2,6,0,9,0,11,7,3] [] Required := by
  refine splitGap ?_ step353751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353752⟩, True.intro⟩, True.intro⟩, step353753⟩, True.intro⟩, step353754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263524 : Forces 13 101 13 [1,4,0,12,2,6,0,9,0,11,7,3] [] Required := by
  refine priced 10000 [(263,p 0x64c4a0a94730939441c834618830c2),(395,p 0x64c4a0992730839441c834618830c2),(263,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step263525 : Forces 13 101 13 [1,4,0,0,2,6,12,9,0,11,7,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step263526 : Forces 13 101 13 [1,4,0,0,2,6,0,9,12,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step175474 : Forces 13 101 12 [1,4,0,0,2,6,0,9,0,11,7,3] [] Required := by
  refine splitGap ?_ step263522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263523⟩, step263524⟩, True.intro⟩, True.intro⟩, step263525⟩, True.intro⟩, step263526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108820 : Forces 13 101 11 [1,4,0,0,2,6,0,9,0,0,7,3] [] Required := by
  refine splitGap ?_ step175469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175470⟩, step175471⟩, True.intro⟩, True.intro⟩, step175472⟩, True.intro⟩, step175473⟩, step175474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56670 : Forces 13 101 10 [1,4,0,0,2,6,0,9,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108820
  decide +kernel

theorem step175475 : Forces 13 101 12 [1,4,0,0,2,6,0,0,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step175476 : Forces 13 101 12 [1,4,11,0,2,6,0,0,9,0,7,3] [] Required := by
  refine priced 10003 [(667,p 0x19314932992730939478c41862083102),(666,p 0x1929492678e73073942908),(1334,p 0x294a2239ce)] ?_
  decide +kernel

theorem step175477 : Forces 13 101 12 [1,4,0,11,2,6,0,0,9,0,7,3] [] Required := by
  refine priced 9998 [(588,p 0x19314932992730939439c834618830c2),(294,p 0x1931492e990730839439c834518828c2),(1177,p 0x2d4a2239ce)] ?_
  decide +kernel

theorem step263527 : Forces 13 101 13 [1,4,0,0,2,6,11,0,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step263528 : Forces 13 101 13 [1,4,12,0,2,6,11,0,9,0,7,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step263529 : Forces 13 101 13 [1,4,0,12,2,6,11,0,9,0,7,3] [] Required := by
  refine priced 10004 [(455,p 0xc98a499290712830941442083c618830c2),(1363,p 0x19294926420e1c318818c2)] ?_
  decide +kernel

theorem step353755 : Forces 13 101 14 [1,4,0,0,2,6,11,12,9,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353756 : Forces 13 101 14 [1,4,13,0,2,6,11,12,9,0,7,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step353757 : Forces 13 101 14 [1,4,0,13,2,6,11,12,9,0,7,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step353758 : Forces 13 101 14 [1,4,0,0,2,6,11,12,9,13,7,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step263530 : Forces 13 101 13 [1,4,0,0,2,6,11,12,9,0,7,3] [] Required := by
  refine splitGap ?_ step353755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353756⟩, step353757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263531 : Forces 13 101 13 [1,4,0,0,2,6,11,0,9,12,7,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step175478 : Forces 13 101 12 [1,4,0,0,2,6,11,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step263527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263528⟩, step263529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263530⟩, True.intro⟩, step263531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263532 : Forces 13 101 13 [1,4,0,0,2,6,0,11,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step263533 : Forces 13 101 13 [1,4,12,0,2,6,0,11,9,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a92730939478c41862083102),(1539,p 0xa52839ce)] ?_
  decide +kernel

theorem step263534 : Forces 13 101 13 [1,4,0,12,2,6,0,11,9,0,7,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step263535 : Forces 13 101 13 [1,4,0,0,2,6,12,11,9,0,7,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step353759 : Forces 13 101 14 [1,4,0,0,2,6,0,11,9,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353760 : Forces 13 101 14 [1,4,13,0,2,6,0,11,9,12,7,3] [] Required := by
  refine priced 13 [(1,p 0xa92730939478c41862083102)] ?_
  decide +kernel

theorem step353761 : Forces 13 101 14 [1,4,0,13,2,6,0,11,9,12,7,3] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step353762 : Forces 13 101 14 [1,4,0,0,2,6,13,11,9,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step263536 : Forces 13 101 13 [1,4,0,0,2,6,0,11,9,12,7,3] [] Required := by
  refine splitGap ?_ step353759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353760⟩, step353761⟩, True.intro⟩, True.intro⟩, step353762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175479 : Forces 13 101 12 [1,4,0,0,2,6,0,11,9,0,7,3] [] Required := by
  refine splitGap ?_ step263532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263533⟩, step263534⟩, True.intro⟩, True.intro⟩, step263535⟩, True.intro⟩, True.intro⟩, step263536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263537 : Forces 13 101 13 [1,4,0,0,2,6,0,0,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step263538 : Forces 13 101 13 [1,4,12,0,2,6,0,0,9,11,7,3] [] Required := by
  refine priced 9999 [(588,p 0x32a92730939478c41862083102),(1177,p 0x2678e73073942908)] ?_
  decide +kernel

theorem step263539 : Forces 13 101 13 [1,4,0,12,2,6,0,0,9,11,7,3] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step263540 : Forces 13 101 13 [1,4,0,0,2,6,12,0,9,11,7,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step263541 : Forces 13 101 13 [1,4,0,0,2,6,0,12,9,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step175480 : Forces 13 101 12 [1,4,0,0,2,6,0,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step263537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263538⟩, step263539⟩, True.intro⟩, True.intro⟩, step263540⟩, step263541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108821 : Forces 13 101 11 [1,4,0,0,2,6,0,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step175475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175476⟩, step175477⟩, True.intro⟩, True.intro⟩, step175478⟩, step175479⟩, True.intro⟩, step175480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56671 : Forces 13 101 10 [1,4,0,0,2,6,0,0,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108821
  decide +kernel

theorem step175481 : Forces 13 101 12 [1,4,0,0,2,6,0,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step175482 : Forces 13 101 12 [1,4,11,0,2,6,0,0,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step175483 : Forces 13 101 12 [1,4,0,11,2,6,0,0,0,9,7,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step175484 : Forces 13 101 12 [1,4,0,0,2,6,11,0,0,9,7,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step263542 : Forces 13 101 13 [1,4,0,0,2,6,0,11,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263543 : Forces 13 101 13 [1,4,12,0,2,6,0,11,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263544 : Forces 13 101 13 [1,4,0,12,2,6,0,11,0,9,7,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step263545 : Forces 13 101 13 [1,4,0,0,2,6,12,11,0,9,7,3] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step353763 : Forces 13 101 14 [1,4,0,0,2,6,0,11,12,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step406198 : Forces 13 101 15 [1,4,13,0,2,6,0,11,12,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406199 : Forces 13 101 15 [1,4,13,14,2,6,0,11,12,9,7,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step406200 : Forces 13 101 15 [1,4,13,0,2,6,14,11,12,9,7,3] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step353764 : Forces 13 101 14 [1,4,13,0,2,6,0,11,12,9,7,3] [] Required := by
  refine splitGap ?_ step406198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406199⟩, True.intro⟩, True.intro⟩, step406200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353765 : Forces 13 101 14 [1,4,0,13,2,6,0,11,12,9,7,3] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step353766 : Forces 13 101 14 [1,4,0,0,2,6,13,11,12,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step263546 : Forces 13 101 13 [1,4,0,0,2,6,0,11,12,9,7,3] [] Required := by
  refine splitGap ?_ step353763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353764⟩, step353765⟩, True.intro⟩, True.intro⟩, step353766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175485 : Forces 13 101 12 [1,4,0,0,2,6,0,11,0,9,7,3] [] Required := by
  refine splitGap ?_ step263542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263543⟩, step263544⟩, True.intro⟩, True.intro⟩, step263545⟩, True.intro⟩, step263546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175486 : Forces 13 101 12 [1,4,0,0,2,6,0,0,11,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step108822 : Forces 13 101 11 [1,4,0,0,2,6,0,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step175481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175482⟩, step175483⟩, True.intro⟩, True.intro⟩, step175484⟩, step175485⟩, step175486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56672 : Forces 13 101 10 [1,4,0,0,2,6,0,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108822
  decide +kernel

theorem step25727 : Forces 13 101 9 [1,4,0,0,2,6,0,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step56666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56667⟩, step56668⟩, True.intro⟩, True.intro⟩, step56669⟩, step56670⟩, step56671⟩, step56672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11672 : Forces 13 101 8 [1,4,0,0,2,6,0,0,0,0,7,3] [] Required := by
  refine advance 4 6 ?_ step25727
  decide +kernel

theorem step4935 : Forces 13 101 7 [1,4,0,0,2,6,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step11665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11666⟩, step11667⟩, True.intro⟩, True.intro⟩, step11668⟩, step11669⟩, step11670⟩, step11671⟩, step11672⟩, True.intro⟩
  decide +kernel

theorem step11673 : Forces 13 101 8 [1,4,0,0,2,0,6,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step25728 : Forces 13 101 9 [1,4,7,0,2,0,6,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step25729 : Forces 13 101 9 [1,4,7,8,2,0,6,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step25730 : Forces 13 101 9 [1,4,7,0,2,8,6,0,0,0,0,3] [] Required := by
  refine priced 10004 [(370,p 0x659659310714830a41488e41872083902),(133,p 0x659655290712830941478e41872083902),(793,p 0x196534c841c2908),(1164,p 0xcaa4a52)] ?_
  decide +kernel

theorem step25731 : Forces 13 101 9 [1,4,7,0,2,0,6,8,0,0,0,3] [] Required := by
  refine priced 10001 [(556,p 0x65964b4a0524e44831468a41852082902),(555,p 0x6595ca4a04a4e44831468a41852082902),(556,p 0x65525291a318a),(1111,p 0x195494a4318c)] ?_
  decide +kernel

theorem step56673 : Forces 13 101 10 [1,4,7,0,2,0,6,0,8,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step56674 : Forces 13 101 10 [1,4,7,9,2,0,6,0,8,0,0,3] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step56675 : Forces 13 101 10 [1,4,7,0,2,9,6,0,8,0,0,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step56676 : Forces 13 101 10 [1,4,7,0,2,0,6,9,8,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x32c98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step108823 : Forces 13 101 11 [1,4,7,0,2,0,6,0,8,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step108824 : Forces 13 101 11 [1,4,7,10,2,0,6,0,8,9,0,3] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step108825 : Forces 13 101 11 [1,4,7,0,2,10,6,0,8,9,0,3] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step108826 : Forces 13 101 11 [1,4,7,0,2,0,6,10,8,9,0,3] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831478a41852082902),(834,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step406201 : Forces 13 101 15 [1,4,7,0,2,0,6,0,8,9,10,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step406202 : Forces 13 101 15 [1,4,7,14,2,0,6,0,8,9,10,3] [] Required := by
  refine collision 1 5 8 11 27 ?_
  decide +kernel

theorem step406203 : Forces 13 101 15 [1,4,7,0,2,14,6,0,8,9,10,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step406204 : Forces 13 101 15 [1,4,7,0,2,0,6,14,8,9,10,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step353767 : Forces 13 101 14 [1,4,7,0,2,0,6,0,8,9,10,3] [] Required := by
  refine splitGap ?_ step406201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406202⟩, True.intro⟩, step406203⟩, True.intro⟩, step406204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263547 : Forces 13 101 13 [1,4,7,0,2,0,6,0,8,9,10,3] [] Required := by
  refine advance 10 12 ?_ step353767
  decide +kernel

theorem step175487 : Forces 13 101 12 [1,4,7,0,2,0,6,0,8,9,10,3] [] Required := by
  refine advance 0 3 ?_ step263547
  decide +kernel

theorem step108827 : Forces 13 101 11 [1,4,7,0,2,0,6,0,8,9,10,3] [] Required := by
  refine advance 1 3 ?_ step175487
  decide +kernel

theorem step56677 : Forces 13 101 10 [1,4,7,0,2,0,6,0,8,9,0,3] [] Required := by
  refine splitGap ?_ step108823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108824⟩, True.intro⟩, step108825⟩, True.intro⟩, step108826⟩, True.intro⟩, True.intro⟩, step108827⟩, True.intro⟩
  decide +kernel

theorem step56678 : Forces 13 101 10 [1,4,7,0,2,0,6,0,8,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step25732 : Forces 13 101 9 [1,4,7,0,2,0,6,0,8,0,0,3] [] Required := by
  refine splitGap ?_ step56673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56674⟩, True.intro⟩, step56675⟩, True.intro⟩, step56676⟩, True.intro⟩, step56677⟩, step56678⟩, True.intro⟩
  decide +kernel

theorem step56679 : Forces 13 101 10 [1,4,7,0,2,0,6,0,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step56680 : Forces 13 101 10 [1,4,7,9,2,0,6,0,0,8,0,3] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step56681 : Forces 13 101 10 [1,4,7,0,2,9,6,0,0,8,0,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step56682 : Forces 13 101 10 [1,4,7,0,2,0,6,9,0,8,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x62d625291a318a)] ?_
  decide +kernel

theorem step56683 : Forces 13 101 10 [1,4,7,0,2,0,6,0,9,8,0,3] [] Required := by
  refine priced 11 [(1,p 0x3262d431692a520e44831468a41852082902),(1,p 0x19316a26420e3c73142908)] ?_
  decide +kernel

theorem step56684 : Forces 13 101 10 [1,4,7,0,2,0,6,0,0,8,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step25733 : Forces 13 101 9 [1,4,7,0,2,0,6,0,0,8,0,3] [] Required := by
  refine splitGap ?_ step56679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56680⟩, True.intro⟩, step56681⟩, True.intro⟩, step56682⟩, step56683⟩, True.intro⟩, step56684⟩, True.intro⟩
  decide +kernel

theorem step25734 : Forces 13 101 9 [1,4,7,0,2,0,6,0,0,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step11674 : Forces 13 101 8 [1,4,7,0,2,0,6,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step25728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25729⟩, True.intro⟩, step25730⟩, True.intro⟩, step25731⟩, step25732⟩, step25733⟩, step25734⟩, True.intro⟩
  decide +kernel

theorem step11675 : Forces 13 101 8 [1,4,0,7,2,0,6,0,0,0,0,3] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step11676 : Forces 13 101 8 [1,4,0,0,2,7,6,0,0,0,0,3] [] Required := by
  refine priced 10005 [(417,p 0xcb2cb25a0e29061282913c718838c2),(416,p 0x32caa990838d1c318818c2),(834,p 0x32caa990838b1c318818c2),(416,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step25735 : Forces 13 101 9 [1,4,0,0,2,0,6,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step25736 : Forces 13 101 9 [1,4,8,0,2,0,6,7,0,0,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step25737 : Forces 13 101 9 [1,4,0,8,2,0,6,7,0,0,0,3] [] Required := by
  refine priced 28 [(1,p 0x65964c4a0524e4c8314418834518828c2),(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x65964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step25738 : Forces 13 101 9 [1,4,0,0,2,8,6,7,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step25739 : Forces 13 101 9 [1,4,0,0,2,0,6,7,8,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step56685 : Forces 13 101 10 [1,4,0,0,2,0,6,7,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step56686 : Forces 13 101 10 [1,4,9,0,2,0,6,7,0,8,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step56687 : Forces 13 101 10 [1,4,0,9,2,0,6,7,0,8,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step56688 : Forces 13 101 10 [1,4,0,0,2,9,6,7,0,8,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step56689 : Forces 13 101 10 [1,4,0,0,2,0,6,7,9,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step108828 : Forces 13 101 11 [1,4,0,0,2,0,6,7,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175488 : Forces 13 101 12 [1,4,10,0,2,0,6,7,0,8,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step175489 : Forces 13 101 12 [1,4,10,11,2,0,6,7,0,8,9,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175490 : Forces 13 101 12 [1,4,10,0,2,11,6,7,0,8,9,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step175491 : Forces 13 101 12 [1,4,10,0,2,0,6,7,11,8,9,3] [] Required := by
  refine priced 10 [(1,p 0x4c931468c41852082902)] ?_
  decide +kernel

theorem step108829 : Forces 13 101 11 [1,4,10,0,2,0,6,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step175488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175489⟩, True.intro⟩, step175490⟩, True.intro⟩, True.intro⟩, step175491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108830 : Forces 13 101 11 [1,4,0,10,2,0,6,7,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108831 : Forces 13 101 11 [1,4,0,0,2,10,6,7,0,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step108832 : Forces 13 101 11 [1,4,0,0,2,0,6,7,10,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step56690 : Forces 13 101 10 [1,4,0,0,2,0,6,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step108828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108829⟩, step108830⟩, True.intro⟩, step108831⟩, True.intro⟩, True.intro⟩, step108832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25740 : Forces 13 101 9 [1,4,0,0,2,0,6,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step56685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56686⟩, step56687⟩, True.intro⟩, step56688⟩, True.intro⟩, True.intro⟩, step56689⟩, True.intro⟩, step56690⟩, True.intro⟩
  decide +kernel

theorem step56691 : Forces 13 101 10 [1,4,0,0,2,0,6,7,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step56692 : Forces 13 101 10 [1,4,9,0,2,0,6,7,0,0,8,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step56693 : Forces 13 101 10 [1,4,0,9,2,0,6,7,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56694 : Forces 13 101 10 [1,4,0,0,2,9,6,7,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step56695 : Forces 13 101 10 [1,4,0,0,2,0,6,7,9,0,8,3] [] Required := by
  refine priced 41 [(1,p 0x19314918a40b51c992628f2c518828c2),(2,p 0x19314916a40a51c992628f2c518828c2),(1,p 0x19314916a40a51c890628d2c518828c2),(1,p 0x5ca52478e628b1c318818c2)] ?_
  decide +kernel

theorem step108833 : Forces 13 101 11 [1,4,0,0,2,0,6,7,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263548 : Forces 13 101 13 [1,4,10,0,2,0,6,7,0,9,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263549 : Forces 13 101 13 [1,4,10,12,2,0,6,7,0,9,8,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step263550 : Forces 13 101 13 [1,4,10,0,2,12,6,7,0,9,8,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step263551 : Forces 13 101 13 [1,4,10,0,2,0,6,7,12,9,8,3] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step175492 : Forces 13 101 12 [1,4,10,0,2,0,6,7,0,9,8,3] [] Required := by
  refine splitGap ?_ step263548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263549⟩, True.intro⟩, step263550⟩, True.intro⟩, True.intro⟩, step263551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108834 : Forces 13 101 11 [1,4,10,0,2,0,6,7,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step175492
  decide +kernel

theorem step108835 : Forces 13 101 11 [1,4,0,10,2,0,6,7,0,9,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step108836 : Forces 13 101 11 [1,4,0,0,2,10,6,7,0,9,8,3] [] Required := by
  refine priced 10 [(1,p 0xb92940b1c318818c2),(1,p 0x992940b1c318818c2),(3,p 0x25291618c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step108837 : Forces 13 101 11 [1,4,0,0,2,0,6,7,10,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step56696 : Forces 13 101 10 [1,4,0,0,2,0,6,7,0,9,8,3] [] Required := by
  refine splitGap ?_ step108833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108834⟩, step108835⟩, True.intro⟩, step108836⟩, True.intro⟩, True.intro⟩, step108837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25741 : Forces 13 101 9 [1,4,0,0,2,0,6,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step56691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56692⟩, step56693⟩, True.intro⟩, step56694⟩, True.intro⟩, True.intro⟩, step56695⟩, step56696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11677 : Forces 13 101 8 [1,4,0,0,2,0,6,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step25735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25736⟩, step25737⟩, True.intro⟩, step25738⟩, True.intro⟩, True.intro⟩, step25739⟩, step25740⟩, step25741⟩, True.intro⟩
  decide +kernel

end Pure13L101
