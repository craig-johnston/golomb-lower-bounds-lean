import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35468 : Forces 13 101 9 [1,4,0,0,3,6,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step35469 : Forces 13 101 9 [1,4,8,0,3,6,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730939468c41862083102),(1667,p 0x64a52839ce)] ?_
  decide +kernel

theorem step35470 : Forces 13 101 9 [1,4,0,8,3,6,0,7,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65964c4a0a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step35471 : Forces 13 101 9 [1,4,0,0,3,6,8,7,0,0,0,2] [] Required := by
  refine priced 9996 [(166,p 0x65964c4a0624e312618929544818840c2),(41,p 0x65964c4a0624e292614929344818840c2),(166,p 0x65964c4a0624e29261492933c618830c2),(83,p 0x19653252812938d1c318818c2),(1204,p 0xcb2992940b1c318818c2),(83,p 0xcaa992940b1c318818c2)] ?_
  decide +kernel

theorem step35472 : Forces 13 101 9 [1,4,0,0,3,6,0,7,8,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314918a41524e612728f34518828c2),(1,p 0x64a52818c6),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step135303 : Forces 13 101 11 [1,4,0,0,3,6,0,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step211918 : Forces 13 101 12 [1,4,10,0,3,6,0,7,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step211919 : Forces 13 101 12 [1,4,10,11,3,6,0,7,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step211920 : Forces 13 101 12 [1,4,10,0,3,6,11,7,0,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a326250292714930a49488c41862083102),(3,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step211921 : Forces 13 101 12 [1,4,10,0,3,6,0,7,11,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step304541 : Forces 13 101 13 [1,4,10,0,3,6,0,7,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step304542 : Forces 13 101 13 [1,4,10,12,3,6,0,7,0,8,11,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step304543 : Forces 13 101 13 [1,4,10,0,3,6,12,7,0,8,11,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step304544 : Forces 13 101 13 [1,4,10,0,3,6,0,7,12,8,11,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step211922 : Forces 13 101 12 [1,4,10,0,3,6,0,7,0,8,11,2] [] Required := by
  refine splitGap ?_ step304541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304542⟩, True.intro⟩, True.intro⟩, step304543⟩, True.intro⟩, step304544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135304 : Forces 13 101 11 [1,4,10,0,3,6,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step211918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step211919⟩, True.intro⟩, True.intro⟩, step211920⟩, True.intro⟩, step211921⟩, True.intro⟩, step211922⟩, True.intro⟩
  decide +kernel

theorem step135305 : Forces 13 101 11 [1,4,0,10,3,6,0,7,0,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step135306 : Forces 13 101 11 [1,4,0,0,3,6,10,7,0,8,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e292614929134618830c2),(769,p 0x64c5a8a92940d24318818c2),(769,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step211923 : Forces 13 101 12 [1,4,0,0,3,6,0,7,10,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step211924 : Forces 13 101 12 [1,4,11,0,3,6,0,7,10,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step211925 : Forces 13 101 12 [1,4,0,11,3,6,0,7,10,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0x19316a18b48c5a0a94730939441c834618830c2),(166,p 0x19316a18b48c5a0990730839439c834618830c2)] ?_
  decide +kernel

theorem step211926 : Forces 13 101 12 [1,4,0,0,3,6,11,7,10,8,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step304545 : Forces 13 101 13 [1,4,0,0,3,6,0,7,10,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step304546 : Forces 13 101 13 [1,4,12,0,3,6,0,7,10,8,11,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step304547 : Forces 13 101 13 [1,4,0,12,3,6,0,7,10,8,11,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step304548 : Forces 13 101 13 [1,4,0,0,3,6,12,7,10,8,11,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step211927 : Forces 13 101 12 [1,4,0,0,3,6,0,7,10,8,11,2] [] Required := by
  refine splitGap ?_ step304545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304546⟩, step304547⟩, True.intro⟩, True.intro⟩, step304548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135307 : Forces 13 101 11 [1,4,0,0,3,6,0,7,10,8,0,2] [] Required := by
  refine splitGap ?_ step211923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211924⟩, step211925⟩, True.intro⟩, True.intro⟩, step211926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211927⟩, True.intro⟩
  decide +kernel

theorem step211928 : Forces 13 101 12 [1,4,0,0,3,6,0,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step377649 : Forces 13 101 14 [1,4,11,0,3,6,0,7,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step377650 : Forces 13 101 14 [1,4,11,13,3,6,0,7,0,8,10,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step377651 : Forces 13 101 14 [1,4,11,0,3,6,13,7,0,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step377652 : Forces 13 101 14 [1,4,11,0,3,6,0,7,13,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step304549 : Forces 13 101 13 [1,4,11,0,3,6,0,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step377649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377650⟩, True.intro⟩, True.intro⟩, step377651⟩, True.intro⟩, step377652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211929 : Forces 13 101 12 [1,4,11,0,3,6,0,7,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step304549
  decide +kernel

theorem step211930 : Forces 13 101 12 [1,4,0,11,3,6,0,7,0,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step211931 : Forces 13 101 12 [1,4,0,0,3,6,11,7,0,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step211932 : Forces 13 101 12 [1,4,0,0,3,6,0,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step135308 : Forces 13 101 11 [1,4,0,0,3,6,0,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step211928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211929⟩, step211930⟩, True.intro⟩, True.intro⟩, step211931⟩, True.intro⟩, step211932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75415 : Forces 13 101 10 [1,4,0,0,3,6,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step135303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135304⟩, step135305⟩, True.intro⟩, True.intro⟩, step135306⟩, True.intro⟩, step135307⟩, True.intro⟩, step135308⟩, True.intro⟩
  decide +kernel

theorem step35473 : Forces 13 101 9 [1,4,0,0,3,6,0,7,0,8,0,2] [] Required := by
  refine advance 4 6 ?_ step75415
  decide +kernel

theorem step211933 : Forces 13 101 12 [1,4,0,0,3,6,0,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step304550 : Forces 13 101 13 [1,4,11,0,3,6,0,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step304551 : Forces 13 101 13 [1,4,11,12,3,6,0,7,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step377653 : Forces 13 101 14 [1,4,11,0,3,6,12,7,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step377654 : Forces 13 101 14 [1,4,11,13,3,6,12,7,0,0,8,2] [] Required := by
  refine collision 1 4 4 8 28 ?_
  decide +kernel

theorem step418540 : Forces 13 101 15 [1,4,11,0,3,6,12,7,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418541 : Forces 13 101 15 [1,4,11,14,3,6,12,7,13,0,8,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step449918 : Forces 13 101 18 [1,4,11,0,3,6,12,7,13,14,8,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449919 : Forces 13 101 18 [1,4,11,17,3,6,12,7,13,14,8,2] [] Required := by
  refine collision 2 6 8 12 37 ?_
  decide +kernel

theorem step446713 : Forces 13 101 17 [1,4,11,0,3,6,12,7,13,14,8,2] [] Required := by
  refine splitGap ?_ step449918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438616 : Forces 13 101 16 [1,4,11,0,3,6,12,7,13,14,8,2] [] Required := by
  refine advance 0 3 ?_ step446713
  decide +kernel

theorem step418542 : Forces 13 101 15 [1,4,11,0,3,6,12,7,13,14,8,2] [] Required := by
  refine advance 1 3 ?_ step438616
  decide +kernel

theorem step377655 : Forces 13 101 14 [1,4,11,0,3,6,12,7,13,0,8,2] [] Required := by
  refine splitGap ?_ step418540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377656 : Forces 13 101 14 [1,4,11,0,3,6,12,7,0,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step304552 : Forces 13 101 13 [1,4,11,0,3,6,12,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step377653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377655⟩, step377656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377657 : Forces 13 101 14 [1,4,11,0,3,6,0,7,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step377658 : Forces 13 101 14 [1,4,11,13,3,6,0,7,12,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step377659 : Forces 13 101 14 [1,4,11,0,3,6,13,7,12,0,8,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step418543 : Forces 13 101 15 [1,4,11,0,3,6,0,7,12,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418544 : Forces 13 101 15 [1,4,11,14,3,6,0,7,12,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step418545 : Forces 13 101 15 [1,4,11,0,3,6,14,7,12,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step377660 : Forces 13 101 14 [1,4,11,0,3,6,0,7,12,13,8,2] [] Required := by
  refine splitGap ?_ step418543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418544⟩, True.intro⟩, True.intro⟩, step418545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304553 : Forces 13 101 13 [1,4,11,0,3,6,0,7,12,0,8,2] [] Required := by
  refine splitGap ?_ step377657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377658⟩, True.intro⟩, True.intro⟩, step377659⟩, True.intro⟩, True.intro⟩, step377660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377661 : Forces 13 101 14 [1,4,11,0,3,6,0,7,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step377662 : Forces 13 101 14 [1,4,11,13,3,6,0,7,0,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step377663 : Forces 13 101 14 [1,4,11,0,3,6,13,7,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step377664 : Forces 13 101 14 [1,4,11,0,3,6,0,7,13,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step304554 : Forces 13 101 13 [1,4,11,0,3,6,0,7,0,12,8,2] [] Required := by
  refine splitGap ?_ step377661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377662⟩, True.intro⟩, True.intro⟩, step377663⟩, True.intro⟩, step377664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211934 : Forces 13 101 12 [1,4,11,0,3,6,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step304550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304551⟩, True.intro⟩, True.intro⟩, step304552⟩, True.intro⟩, step304553⟩, step304554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211935 : Forces 13 101 12 [1,4,0,11,3,6,0,7,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step304555 : Forces 13 101 13 [1,4,0,0,3,6,11,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step304556 : Forces 13 101 13 [1,4,12,0,3,6,11,7,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step304557 : Forces 13 101 13 [1,4,0,12,3,6,11,7,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step377665 : Forces 13 101 14 [1,4,0,0,3,6,11,7,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step377666 : Forces 13 101 14 [1,4,13,0,3,6,11,7,12,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step377667 : Forces 13 101 14 [1,4,0,13,3,6,11,7,12,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step377668 : Forces 13 101 14 [1,4,0,0,3,6,11,7,12,13,8,2] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step304558 : Forces 13 101 13 [1,4,0,0,3,6,11,7,12,0,8,2] [] Required := by
  refine splitGap ?_ step377665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377666⟩, step377667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304559 : Forces 13 101 13 [1,4,0,0,3,6,11,7,0,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step211936 : Forces 13 101 12 [1,4,0,0,3,6,11,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step304555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304556⟩, step304557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304558⟩, step304559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304560 : Forces 13 101 13 [1,4,0,0,3,6,0,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step377669 : Forces 13 101 14 [1,4,12,0,3,6,0,7,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step377670 : Forces 13 101 14 [1,4,12,13,3,6,0,7,11,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step418546 : Forces 13 101 15 [1,4,12,0,3,6,13,7,11,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418547 : Forces 13 101 15 [1,4,12,14,3,6,13,7,11,0,8,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step418548 : Forces 13 101 15 [1,4,12,0,3,6,13,7,11,14,8,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step377671 : Forces 13 101 14 [1,4,12,0,3,6,13,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step418546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418549 : Forces 13 101 15 [1,4,12,0,3,6,0,7,11,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418550 : Forces 13 101 15 [1,4,12,14,3,6,0,7,11,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step418551 : Forces 13 101 15 [1,4,12,0,3,6,14,7,11,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step377672 : Forces 13 101 14 [1,4,12,0,3,6,0,7,11,13,8,2] [] Required := by
  refine splitGap ?_ step418549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418550⟩, True.intro⟩, True.intro⟩, step418551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304561 : Forces 13 101 13 [1,4,12,0,3,6,0,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step377669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377670⟩, True.intro⟩, True.intro⟩, step377671⟩, True.intro⟩, True.intro⟩, step377672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304562 : Forces 13 101 13 [1,4,0,12,3,6,0,7,11,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step304563 : Forces 13 101 13 [1,4,0,0,3,6,12,7,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step377673 : Forces 13 101 14 [1,4,0,0,3,6,0,7,11,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step377674 : Forces 13 101 14 [1,4,13,0,3,6,0,7,11,12,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step377675 : Forces 13 101 14 [1,4,0,13,3,6,0,7,11,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step377676 : Forces 13 101 14 [1,4,0,0,3,6,13,7,11,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step304564 : Forces 13 101 13 [1,4,0,0,3,6,0,7,11,12,8,2] [] Required := by
  refine splitGap ?_ step377673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377674⟩, step377675⟩, True.intro⟩, True.intro⟩, step377676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211937 : Forces 13 101 12 [1,4,0,0,3,6,0,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step304560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304561⟩, step304562⟩, True.intro⟩, True.intro⟩, step304563⟩, True.intro⟩, True.intro⟩, step304564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304565 : Forces 13 101 13 [1,4,0,0,3,6,0,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step377677 : Forces 13 101 14 [1,4,12,0,3,6,0,7,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step377678 : Forces 13 101 14 [1,4,12,13,3,6,0,7,0,11,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step377679 : Forces 13 101 14 [1,4,12,0,3,6,13,7,0,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step418552 : Forces 13 101 15 [1,4,12,0,3,6,0,7,13,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418553 : Forces 13 101 15 [1,4,12,14,3,6,0,7,13,11,8,2] [] Required := by
  refine collision 0 5 8 12 34 ?_
  decide +kernel

theorem step418554 : Forces 13 101 15 [1,4,12,0,3,6,14,7,13,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step377680 : Forces 13 101 14 [1,4,12,0,3,6,0,7,13,11,8,2] [] Required := by
  refine splitGap ?_ step418552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418553⟩, True.intro⟩, True.intro⟩, step418554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304566 : Forces 13 101 13 [1,4,12,0,3,6,0,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step377677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377678⟩, True.intro⟩, True.intro⟩, step377679⟩, True.intro⟩, step377680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304567 : Forces 13 101 13 [1,4,0,12,3,6,0,7,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step304568 : Forces 13 101 13 [1,4,0,0,3,6,12,7,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step304569 : Forces 13 101 13 [1,4,0,0,3,6,0,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step211938 : Forces 13 101 12 [1,4,0,0,3,6,0,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step304565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304566⟩, step304567⟩, True.intro⟩, True.intro⟩, step304568⟩, True.intro⟩, step304569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135309 : Forces 13 101 11 [1,4,0,0,3,6,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step211933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211934⟩, step211935⟩, True.intro⟩, True.intro⟩, step211936⟩, True.intro⟩, step211937⟩, step211938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75416 : Forces 13 101 10 [1,4,0,0,3,6,0,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135309
  decide +kernel

theorem step35474 : Forces 13 101 9 [1,4,0,0,3,6,0,7,0,0,8,2] [] Required := by
  refine advance 4 6 ?_ step75416
  decide +kernel

theorem step15844 : Forces 13 101 8 [1,4,0,0,3,6,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step35468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35469⟩, step35470⟩, True.intro⟩, True.intro⟩, step35471⟩, True.intro⟩, step35472⟩, step35473⟩, step35474⟩, True.intro⟩
  decide +kernel

theorem step35475 : Forces 13 101 9 [1,4,0,0,3,6,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step35476 : Forces 13 101 9 [1,4,8,0,3,6,0,0,7,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0x659314932a92730939478e41862083102),(666,p 0x32b94a4913c73982108),(667,p 0x19294a2239ce),(667,p 0x64a5284210)] ?_
  decide +kernel

theorem step35477 : Forces 13 101 9 [1,4,0,8,3,6,0,0,7,0,0,2] [] Required := by
  refine priced 10001 [(526,p 0x659314932a92730939441c834618830c2),(527,p 0x65931492a990730739439c82c418820c2),(1052,p 0x325294)] ?_
  decide +kernel

theorem step135310 : Forces 13 101 11 [1,4,0,0,3,6,8,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step135311 : Forces 13 101 11 [1,4,10,0,3,6,8,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step135312 : Forces 13 101 11 [1,4,0,10,3,6,8,0,7,0,0,2] [] Required := by
  refine priced 9998 [(588,p 0x32c98a4992d0714830a4144a083c718838c2),(2353,p 0x325294)] ?_
  decide +kernel

theorem step135313 : Forces 13 101 11 [1,4,0,0,3,6,8,10,7,0,0,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step135314 : Forces 13 101 11 [1,4,0,0,3,6,8,0,7,10,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step211939 : Forces 13 101 12 [1,4,0,0,3,6,8,0,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step211940 : Forces 13 101 12 [1,4,11,0,3,6,8,0,7,0,10,2] [] Required := by
  refine priced 4999 [(357,p 0xc98a495250712830841478e41862083102),(2143,p 0xa5284210),(357,p 0x5294)] ?_
  decide +kernel

theorem step211941 : Forces 13 101 12 [1,4,0,11,3,6,8,0,7,0,10,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step211942 : Forces 13 101 12 [1,4,0,0,3,6,8,11,7,0,10,2] [] Required := by
  refine priced 33 [(1,p 0x64c5246290294714a31134618830c2),(5,p 0xc94a48d1c318818c2),(2,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step377681 : Forces 13 101 14 [1,4,0,0,3,6,8,0,7,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step377682 : Forces 13 101 14 [1,4,13,0,3,6,8,0,7,11,10,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step377683 : Forces 13 101 14 [1,4,0,13,3,6,8,0,7,11,10,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step377684 : Forces 13 101 14 [1,4,0,0,3,6,8,13,7,11,10,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step304570 : Forces 13 101 13 [1,4,0,0,3,6,8,0,7,11,10,2] [] Required := by
  refine splitGap ?_ step377681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377682⟩, step377683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211943 : Forces 13 101 12 [1,4,0,0,3,6,8,0,7,11,10,2] [] Required := by
  refine advance 10 12 ?_ step304570
  decide +kernel

theorem step135315 : Forces 13 101 11 [1,4,0,0,3,6,8,0,7,0,10,2] [] Required := by
  refine splitGap ?_ step211939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211940⟩, step211941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211942⟩, True.intro⟩, step211943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75417 : Forces 13 101 10 [1,4,0,0,3,6,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step135310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135311⟩, step135312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135313⟩, True.intro⟩, step135314⟩, step135315⟩, True.intro⟩
  decide +kernel

theorem step35478 : Forces 13 101 9 [1,4,0,0,3,6,8,0,7,0,0,2] [] Required := by
  refine advance 4 6 ?_ step75417
  decide +kernel

theorem step35479 : Forces 13 101 9 [1,4,0,0,3,6,0,8,7,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314918a41524e612728f34518828c2),(1,p 0x64a52818c6),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step135316 : Forces 13 101 11 [1,4,0,0,3,6,0,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step135317 : Forces 13 101 11 [1,4,10,0,3,6,0,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step135318 : Forces 13 101 11 [1,4,0,10,3,6,0,0,7,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d4316932a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step135319 : Forces 13 101 11 [1,4,0,0,3,6,10,0,7,8,0,2] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316932520e290612828f34618830c2),(769,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x19316a12840b1c318818c2)] ?_
  decide +kernel

theorem step135320 : Forces 13 101 11 [1,4,0,0,3,6,0,10,7,8,0,2] [] Required := by
  refine priced 9997 [(714,p 0x3262d4316918b41528e612728f34618830c2),(357,p 0x19316a16b4911ce60e728b1c318818c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step211944 : Forces 13 101 12 [1,4,0,0,3,6,0,0,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step211945 : Forces 13 101 12 [1,4,11,0,3,6,0,0,7,8,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step211946 : Forces 13 101 12 [1,4,0,11,3,6,0,0,7,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step211947 : Forces 13 101 12 [1,4,0,0,3,6,11,0,7,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step211948 : Forces 13 101 12 [1,4,0,0,3,6,0,11,7,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step135321 : Forces 13 101 11 [1,4,0,0,3,6,0,0,7,8,10,2] [] Required := by
  refine splitGap ?_ step211944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211945⟩, step211946⟩, True.intro⟩, True.intro⟩, step211947⟩, step211948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75418 : Forces 13 101 10 [1,4,0,0,3,6,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step135316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135317⟩, step135318⟩, True.intro⟩, True.intro⟩, step135319⟩, step135320⟩, True.intro⟩, True.intro⟩, step135321⟩, True.intro⟩
  decide +kernel

theorem step35480 : Forces 13 101 9 [1,4,0,0,3,6,0,0,7,8,0,2] [] Required := by
  refine advance 4 6 ?_ step75418
  decide +kernel

theorem step211949 : Forces 13 101 12 [1,4,0,0,3,6,0,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step304571 : Forces 13 101 13 [1,4,11,0,3,6,0,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step304572 : Forces 13 101 13 [1,4,11,12,3,6,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step377685 : Forces 13 101 14 [1,4,11,0,3,6,12,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step377686 : Forces 13 101 14 [1,4,11,13,3,6,12,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step418555 : Forces 13 101 15 [1,4,11,0,3,6,12,13,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418556 : Forces 13 101 15 [1,4,11,14,3,6,12,13,7,0,8,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step418557 : Forces 13 101 15 [1,4,11,0,3,6,12,13,7,14,8,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step377687 : Forces 13 101 14 [1,4,11,0,3,6,12,13,7,0,8,2] [] Required := by
  refine splitGap ?_ step418555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377688 : Forces 13 101 14 [1,4,11,0,3,6,12,0,7,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step304573 : Forces 13 101 13 [1,4,11,0,3,6,12,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step377685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377687⟩, True.intro⟩, step377688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377689 : Forces 13 101 14 [1,4,11,0,3,6,0,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step377690 : Forces 13 101 14 [1,4,11,13,3,6,0,12,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step377691 : Forces 13 101 14 [1,4,11,0,3,6,13,12,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step418558 : Forces 13 101 15 [1,4,11,0,3,6,0,12,7,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418559 : Forces 13 101 15 [1,4,11,14,3,6,0,12,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step418560 : Forces 13 101 15 [1,4,11,0,3,6,14,12,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step377692 : Forces 13 101 14 [1,4,11,0,3,6,0,12,7,13,8,2] [] Required := by
  refine splitGap ?_ step418558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418559⟩, True.intro⟩, True.intro⟩, step418560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304574 : Forces 13 101 13 [1,4,11,0,3,6,0,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step377689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377690⟩, True.intro⟩, True.intro⟩, step377691⟩, True.intro⟩, True.intro⟩, step377692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377693 : Forces 13 101 14 [1,4,11,0,3,6,0,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step377694 : Forces 13 101 14 [1,4,11,13,3,6,0,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step377695 : Forces 13 101 14 [1,4,11,0,3,6,13,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step377696 : Forces 13 101 14 [1,4,11,0,3,6,0,13,7,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step304575 : Forces 13 101 13 [1,4,11,0,3,6,0,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step377693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377694⟩, True.intro⟩, True.intro⟩, step377695⟩, step377696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211950 : Forces 13 101 12 [1,4,11,0,3,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step304571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304572⟩, True.intro⟩, True.intro⟩, step304573⟩, step304574⟩, True.intro⟩, step304575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211951 : Forces 13 101 12 [1,4,0,11,3,6,0,0,7,0,8,2] [] Required := by
  refine priced 9996 [(694,p 0x19314932a92730939441c834618830c2),(139,p 0x1931492a990730839439c834618830c2)] ?_
  decide +kernel

theorem step304576 : Forces 13 101 13 [1,4,0,0,3,6,11,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step304577 : Forces 13 101 13 [1,4,12,0,3,6,11,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step304578 : Forces 13 101 13 [1,4,0,12,3,6,11,0,7,0,8,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a4992907128309414420834618830c2),(166,p 0x64c524a928389418420a34618830c2)] ?_
  decide +kernel

theorem step377697 : Forces 13 101 14 [1,4,0,0,3,6,11,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step377698 : Forces 13 101 14 [1,4,13,0,3,6,11,12,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step377699 : Forces 13 101 14 [1,4,0,13,3,6,11,12,7,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step377700 : Forces 13 101 14 [1,4,0,0,3,6,11,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step304579 : Forces 13 101 13 [1,4,0,0,3,6,11,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step377697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377698⟩, step377699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304580 : Forces 13 101 13 [1,4,0,0,3,6,11,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step211952 : Forces 13 101 12 [1,4,0,0,3,6,11,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step304576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304577⟩, step304578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304579⟩, True.intro⟩, step304580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304581 : Forces 13 101 13 [1,4,0,0,3,6,0,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step377701 : Forces 13 101 14 [1,4,12,0,3,6,0,11,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step377702 : Forces 13 101 14 [1,4,12,13,3,6,0,11,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step418561 : Forces 13 101 15 [1,4,12,0,3,6,13,11,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418562 : Forces 13 101 15 [1,4,12,14,3,6,13,11,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step418563 : Forces 13 101 15 [1,4,12,0,3,6,13,11,7,14,8,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step377703 : Forces 13 101 14 [1,4,12,0,3,6,13,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step418561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418564 : Forces 13 101 15 [1,4,12,0,3,6,0,11,7,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418565 : Forces 13 101 15 [1,4,12,14,3,6,0,11,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step418566 : Forces 13 101 15 [1,4,12,0,3,6,14,11,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step377704 : Forces 13 101 14 [1,4,12,0,3,6,0,11,7,13,8,2] [] Required := by
  refine splitGap ?_ step418564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418565⟩, True.intro⟩, True.intro⟩, step418566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304582 : Forces 13 101 13 [1,4,12,0,3,6,0,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step377701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377702⟩, True.intro⟩, True.intro⟩, step377703⟩, True.intro⟩, True.intro⟩, step377704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304583 : Forces 13 101 13 [1,4,0,12,3,6,0,11,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step304584 : Forces 13 101 13 [1,4,0,0,3,6,12,11,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step377705 : Forces 13 101 14 [1,4,0,0,3,6,0,11,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step377706 : Forces 13 101 14 [1,4,13,0,3,6,0,11,7,12,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step377707 : Forces 13 101 14 [1,4,0,13,3,6,0,11,7,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step377708 : Forces 13 101 14 [1,4,0,0,3,6,13,11,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step304585 : Forces 13 101 13 [1,4,0,0,3,6,0,11,7,12,8,2] [] Required := by
  refine splitGap ?_ step377705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377706⟩, step377707⟩, True.intro⟩, True.intro⟩, step377708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211953 : Forces 13 101 12 [1,4,0,0,3,6,0,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step304581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304582⟩, step304583⟩, True.intro⟩, True.intro⟩, step304584⟩, True.intro⟩, True.intro⟩, step304585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304586 : Forces 13 101 13 [1,4,0,0,3,6,0,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step377709 : Forces 13 101 14 [1,4,12,0,3,6,0,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step377710 : Forces 13 101 14 [1,4,12,13,3,6,0,0,7,11,8,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step377711 : Forces 13 101 14 [1,4,12,0,3,6,13,0,7,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step418567 : Forces 13 101 15 [1,4,12,0,3,6,0,13,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418568 : Forces 13 101 15 [1,4,12,14,3,6,0,13,7,11,8,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step418569 : Forces 13 101 15 [1,4,12,0,3,6,14,13,7,11,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step377712 : Forces 13 101 14 [1,4,12,0,3,6,0,13,7,11,8,2] [] Required := by
  refine splitGap ?_ step418567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418568⟩, True.intro⟩, True.intro⟩, step418569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304587 : Forces 13 101 13 [1,4,12,0,3,6,0,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step377709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377710⟩, True.intro⟩, True.intro⟩, step377711⟩, step377712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304588 : Forces 13 101 13 [1,4,0,12,3,6,0,0,7,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step304589 : Forces 13 101 13 [1,4,0,0,3,6,12,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step304590 : Forces 13 101 13 [1,4,0,0,3,6,0,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step211954 : Forces 13 101 12 [1,4,0,0,3,6,0,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step304586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304587⟩, step304588⟩, True.intro⟩, True.intro⟩, step304589⟩, step304590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135322 : Forces 13 101 11 [1,4,0,0,3,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step211949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211950⟩, step211951⟩, True.intro⟩, True.intro⟩, step211952⟩, step211953⟩, True.intro⟩, step211954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75419 : Forces 13 101 10 [1,4,0,0,3,6,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135322
  decide +kernel

theorem step35481 : Forces 13 101 9 [1,4,0,0,3,6,0,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step75419
  decide +kernel

theorem step15845 : Forces 13 101 8 [1,4,0,0,3,6,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step35475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35476⟩, step35477⟩, True.intro⟩, True.intro⟩, step35478⟩, step35479⟩, True.intro⟩, step35480⟩, step35481⟩, True.intro⟩
  decide +kernel

end Pure13L101
