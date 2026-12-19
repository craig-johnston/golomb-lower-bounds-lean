import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21100 : Forces 13 101 8 [2,4,0,0,1,0,0,5,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21101 : Forces 13 101 8 [2,4,7,0,1,0,0,5,0,0,0,3] [] Required := by
  refine priced 9999 [(123,p 0xcb2c9694154c831468a41852082902),(494,p 0xcb2c96941344831468a41852082902),(494,p 0xcb2c94941344831468a41852082902),(617,p 0x195494a489a318a),(124,p 0x195494a479a318a),(617,p 0x65525291e318c)] ?_
  decide +kernel

theorem step21102 : Forces 13 101 8 [2,4,0,7,1,0,0,5,0,0,0,3] [] Required := by
  refine priced 20 [(1,p 0xcb2c9894154c8314418834618828c2),(1,p 0xcb2c98941344831439882c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step21103 : Forces 13 101 8 [2,4,0,0,1,7,0,5,0,0,0,3] [] Required := by
  refine priced 10004 [(690,p 0xcb2c98941528e612729134618830c2),(344,p 0x6594c94a088e73091c318818c2),(345,p 0x65525290e18c4),(1035,p 0x325294)] ?_
  decide +kernel

theorem step48270 : Forces 13 101 9 [2,4,0,0,1,0,7,5,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step48271 : Forces 13 101 9 [2,4,8,0,1,0,7,5,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step48272 : Forces 13 101 9 [2,4,0,8,1,0,7,5,0,0,0,3] [] Required := by
  refine priced 10003 [(118,p 0x65964c4a04a4e4c831441883c618830c2),(823,p 0x65964c4a04a4e4c831439882c518828c2),(118,p 0x65954a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step48273 : Forces 13 101 9 [2,4,0,0,1,8,7,5,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x32cb26250252712930f2c518828c2),(1,p 0x19659252812938d24418820c2),(1,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step48274 : Forces 13 101 9 [2,4,0,0,1,0,7,5,8,0,0,3] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step48275 : Forces 13 101 9 [2,4,0,0,1,0,7,5,0,8,0,3] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c96940a49c890628f2c518828c2),(834,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step98648 : Forces 13 101 10 [2,4,0,0,1,0,7,5,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164647 : Forces 13 101 11 [2,4,9,0,1,0,7,5,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step164648 : Forces 13 101 11 [2,4,9,10,1,0,7,5,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step164649 : Forces 13 101 11 [2,4,9,0,1,10,7,5,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step164650 : Forces 13 101 11 [2,4,9,0,1,0,7,5,10,0,8,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step164651 : Forces 13 101 11 [2,4,9,0,1,0,7,5,0,10,8,3] [] Required := by
  refine priced 11 [(1,p 0x64b4a0524e44831468a41852082902),(1,p 0x264a503c73142908)] ?_
  decide +kernel

theorem step98649 : Forces 13 101 10 [2,4,9,0,1,0,7,5,0,0,8,3] [] Required := by
  refine splitGap ?_ step164647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164648⟩, True.intro⟩, step164649⟩, True.intro⟩, True.intro⟩, step164650⟩, step164651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98650 : Forces 13 101 10 [2,4,0,9,1,0,7,5,0,0,8,3] [] Required := by
  refine priced 10002 [(175,p 0x1964c4a04a4e4c8314418834618830c2),(702,p 0x1964c4a04a4e4c831439882c518828c2),(176,p 0xcb25a5044831439882c518828c2)] ?_
  decide +kernel

theorem step98651 : Forces 13 101 10 [2,4,0,0,1,9,7,5,0,0,8,3] [] Required := by
  refine priced 10000 [(385,p 0x1964c4a05a4e252612929134618830c2),(384,p 0x1964c4a0524e252612928f34518828c2),(193,p 0x32992940b1c318818c2),(961,p 0xa52818c6),(385,p 0x5294)] ?_
  decide +kernel

theorem step98652 : Forces 13 101 10 [2,4,0,0,1,0,7,5,9,0,8,3] [] Required := by
  refine priced 49 [(2,p 0x19314918a40b51c992628f34618828c2),(1,p 0xc98a48c520990628d2c518828c2),(2,p 0xc98a48c520990628d2c518820c2),(1,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step164652 : Forces 13 101 11 [2,4,0,0,1,0,7,5,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164653 : Forces 13 101 11 [2,4,10,0,1,0,7,5,0,9,8,3] [] Required := by
  refine priced 11 [(1,p 0x64b4a0524e44831468a41852082902),(1,p 0x264a503c73142908)] ?_
  decide +kernel

theorem step164654 : Forces 13 101 11 [2,4,0,10,1,0,7,5,0,9,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step164655 : Forces 13 101 11 [2,4,0,0,1,10,7,5,0,9,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step164656 : Forces 13 101 11 [2,4,0,0,1,0,7,5,10,9,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step98653 : Forces 13 101 10 [2,4,0,0,1,0,7,5,0,9,8,3] [] Required := by
  refine splitGap ?_ step164652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164653⟩, step164654⟩, True.intro⟩, step164655⟩, True.intro⟩, True.intro⟩, step164656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48276 : Forces 13 101 9 [2,4,0,0,1,0,7,5,0,0,8,3] [] Required := by
  refine splitGap ?_ step98648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98649⟩, step98650⟩, True.intro⟩, step98651⟩, True.intro⟩, True.intro⟩, step98652⟩, step98653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21104 : Forces 13 101 8 [2,4,0,0,1,0,7,5,0,0,0,3] [] Required := by
  refine splitGap ?_ step48270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48271⟩, step48272⟩, True.intro⟩, step48273⟩, True.intro⟩, True.intro⟩, step48274⟩, step48275⟩, step48276⟩, True.intro⟩
  decide +kernel

theorem step21105 : Forces 13 101 8 [2,4,0,0,1,0,0,5,7,0,0,3] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step48277 : Forces 13 101 9 [2,4,0,0,1,0,0,5,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step48278 : Forces 13 101 9 [2,4,8,0,1,0,0,5,0,7,0,3] [] Required := by
  refine priced 10001 [(199,p 0x64c5a8c9894154c931478c41862083102),(132,p 0x64c5a8c98941544831468c41852082902),(397,p 0x64c5a8c96941544831468a41852082902),(133,p 0x64c5a8c96941344831468a41852082902),(662,p 0x64c5a899294113c63142908),(331,p 0xc96b5094a489a318a)] ?_
  decide +kernel

theorem step48279 : Forces 13 101 9 [2,4,0,8,1,0,0,5,0,7,0,3] [] Required := by
  refine priced 84 [(1,p 0x64c5a8c9894134c8314418834618830c2),(7,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8a94941144831439882c518828c2)] ?_
  decide +kernel

theorem step48280 : Forces 13 101 9 [2,4,0,0,1,8,0,5,0,7,0,3] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8c98941524e610728f34618828c2),(715,p 0x64c5a8a9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step48281 : Forces 13 101 9 [2,4,0,0,1,0,8,5,0,7,0,3] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c96940a49c890628f2c518828c2),(834,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step48282 : Forces 13 101 9 [2,4,0,0,1,0,0,5,8,7,0,3] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a990628f34518828c2),(298,p 0x64c5a862d231682a990628f2c518828c2),(75,p 0x64c5a862d2316826990628f2c518828c2),(74,p 0x64c5a862d2316826890628f2c518828c2),(299,p 0x64c5a862d2316826890628d2c518828c2),(75,p 0x3262d4316922890628d2c518818c2),(149,p 0x19316a2278e628d1c318818c2),(373,p 0x19316a2278e628b1c318818c2),(149,p 0x19316a1e78c628b1c318818c2),(75,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step98654 : Forces 13 101 10 [2,4,0,0,1,0,0,5,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step98655 : Forces 13 101 10 [2,4,9,0,1,0,0,5,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step98656 : Forces 13 101 10 [2,4,0,9,1,0,0,5,0,7,8,3] [] Required := by
  refine priced 10002 [(175,p 0xc9894134c8314418834618830c2),(702,p 0xc9894134c831439882c518828c2),(176,p 0xc96941144831439882c518828c2)] ?_
  decide +kernel

theorem step348145 : Forces 13 101 13 [2,4,0,0,1,9,0,5,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348146 : Forces 13 101 13 [2,4,12,0,1,9,0,5,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step348147 : Forces 13 101 13 [2,4,0,12,1,9,0,5,0,7,8,3] [] Required := by
  refine priced 125 [(8,p 0x64c4a0a94730939441c834618830c2),(2,p 0x64c4a0990730839439c834618830c2),(1,p 0x2a4a5044839839ca24418818c2)] ?_
  decide +kernel

theorem step348148 : Forces 13 101 13 [2,4,0,0,1,9,12,5,0,7,8,3] [] Required := by
  refine priced 9999 [(588,p 0x64c4a0524e252612929134618828c2),(588,p 0xa92940b1c318818c2),(589,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step348149 : Forces 13 101 13 [2,4,0,0,1,9,0,5,12,7,8,3] [] Required := by
  refine priced 10002 [(75,p 0x1524e610728f34518828c2),(298,p 0x1524e610728f2c518828c2),(75,p 0x1324e610728f2c518828c2),(74,p 0x1320e610728f2c518828c2),(299,p 0x1320e610728d2c518828c2),(75,p 0x1120e610728d2c518818c2),(149,p 0x111ce60e728d1c318818c2),(373,p 0x111ce60e728b1c318818c2),(149,p 0x78e730b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step251831 : Forces 13 101 12 [2,4,0,0,1,9,0,5,0,7,8,3] [] Required := by
  refine splitGap ?_ step348145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348146⟩, step348147⟩, True.intro⟩, True.intro⟩, step348148⟩, True.intro⟩, step348149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164657 : Forces 13 101 11 [2,4,0,0,1,9,0,5,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step251831
  decide +kernel

theorem step98657 : Forces 13 101 10 [2,4,0,0,1,9,0,5,0,7,8,3] [] Required := by
  refine advance 4 6 ?_ step164657
  decide +kernel

theorem step164658 : Forces 13 101 11 [2,4,0,0,1,0,9,5,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164659 : Forces 13 101 11 [2,4,10,0,1,0,9,5,0,7,8,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step164660 : Forces 13 101 11 [2,4,0,10,1,0,9,5,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step164661 : Forces 13 101 11 [2,4,0,0,1,10,9,5,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step164662 : Forces 13 101 11 [2,4,0,0,1,0,9,5,10,7,8,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step98658 : Forces 13 101 10 [2,4,0,0,1,0,9,5,0,7,8,3] [] Required := by
  refine splitGap ?_ step164658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164659⟩, step164660⟩, True.intro⟩, step164661⟩, True.intro⟩, True.intro⟩, step164662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98659 : Forces 13 101 10 [2,4,0,0,1,0,0,5,9,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step48283 : Forces 13 101 9 [2,4,0,0,1,0,0,5,0,7,8,3] [] Required := by
  refine splitGap ?_ step98654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98655⟩, step98656⟩, True.intro⟩, step98657⟩, step98658⟩, True.intro⟩, step98659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21106 : Forces 13 101 8 [2,4,0,0,1,0,0,5,0,7,0,3] [] Required := by
  refine splitGap ?_ step48277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48278⟩, step48279⟩, True.intro⟩, step48280⟩, step48281⟩, True.intro⟩, step48282⟩, True.intro⟩, step48283⟩, True.intro⟩
  decide +kernel

theorem step48284 : Forces 13 101 9 [2,4,0,0,1,0,0,5,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step48285 : Forces 13 101 9 [2,4,8,0,1,0,0,5,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x32c96941344831468a41852082902),(1,p 0x5494a489a318a)] ?_
  decide +kernel

theorem step48286 : Forces 13 101 9 [2,4,0,8,1,0,0,5,0,0,7,3] [] Required := by
  refine priced 73 [(5,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941544831431882c518828c2),(1,p 0x32c96941344731431882c518828c2),(4,p 0xa52839ce)] ?_
  decide +kernel

theorem step48287 : Forces 13 101 9 [2,4,0,0,1,8,0,5,0,0,7,3] [] Required := by
  refine priced 9999 [(714,p 0x32c98941524e612728f34618828c2),(715,p 0x194c94a088e730b1c318818c2),(714,p 0x5294)] ?_
  decide +kernel

theorem step98660 : Forces 13 101 10 [2,4,0,0,1,0,8,5,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step98661 : Forces 13 101 10 [2,4,9,0,1,0,8,5,0,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step98662 : Forces 13 101 10 [2,4,0,9,1,0,8,5,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98663 : Forces 13 101 10 [2,4,0,0,1,9,8,5,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98664 : Forces 13 101 10 [2,4,0,0,1,0,8,5,9,0,7,3] [] Required := by
  refine priced 49 [(2,p 0x19314918a40b51c992628f34618828c2),(1,p 0xc98a48c520990628d2c518828c2),(2,p 0xc98a48c520990628d2c518820c2),(1,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step251832 : Forces 13 101 12 [2,4,0,0,1,0,8,5,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step348150 : Forces 13 101 13 [2,4,11,0,1,0,8,5,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step348151 : Forces 13 101 13 [2,4,11,12,1,0,8,5,0,9,7,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step348152 : Forces 13 101 13 [2,4,11,0,1,12,8,5,0,9,7,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step348153 : Forces 13 101 13 [2,4,11,0,1,0,8,5,12,9,7,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step251833 : Forces 13 101 12 [2,4,11,0,1,0,8,5,0,9,7,3] [] Required := by
  refine splitGap ?_ step348150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348151⟩, True.intro⟩, step348152⟩, True.intro⟩, True.intro⟩, step348153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251834 : Forces 13 101 12 [2,4,0,11,1,0,8,5,0,9,7,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step251835 : Forces 13 101 12 [2,4,0,0,1,11,8,5,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step251836 : Forces 13 101 12 [2,4,0,0,1,0,8,5,11,9,7,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step164663 : Forces 13 101 11 [2,4,0,0,1,0,8,5,0,9,7,3] [] Required := by
  refine splitGap ?_ step251832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251833⟩, step251834⟩, True.intro⟩, step251835⟩, True.intro⟩, True.intro⟩, step251836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98665 : Forces 13 101 10 [2,4,0,0,1,0,8,5,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step164663
  decide +kernel

theorem step48288 : Forces 13 101 9 [2,4,0,0,1,0,8,5,0,0,7,3] [] Required := by
  refine splitGap ?_ step98660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98661⟩, step98662⟩, True.intro⟩, step98663⟩, True.intro⟩, True.intro⟩, step98664⟩, step98665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48289 : Forces 13 101 9 [2,4,0,0,1,0,0,5,8,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a992628f2c518828c2),(527,p 0x326292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step98666 : Forces 13 101 10 [2,4,0,0,1,0,0,5,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step98667 : Forces 13 101 10 [2,4,9,0,1,0,0,5,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step98668 : Forces 13 101 10 [2,4,0,9,1,0,0,5,0,8,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98669 : Forces 13 101 10 [2,4,0,0,1,9,0,5,0,8,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step251837 : Forces 13 101 12 [2,4,0,0,1,0,9,5,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step251838 : Forces 13 101 12 [2,4,11,0,1,0,9,5,0,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step251839 : Forces 13 101 12 [2,4,0,11,1,0,9,5,0,8,7,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step251840 : Forces 13 101 12 [2,4,0,0,1,11,9,5,0,8,7,3] [] Required := by
  refine priced 9997 [(120,p 0x64c4a0624e292612929134618828c2),(362,p 0x64c4a0524e252612929134618828c2),(120,p 0x64c4a0524e25261292912c518828c2),(1205,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step251841 : Forces 13 101 12 [2,4,0,0,1,0,9,5,11,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step164664 : Forces 13 101 11 [2,4,0,0,1,0,9,5,0,8,7,3] [] Required := by
  refine splitGap ?_ step251837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251838⟩, step251839⟩, True.intro⟩, step251840⟩, True.intro⟩, True.intro⟩, step251841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98670 : Forces 13 101 10 [2,4,0,0,1,0,9,5,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step164664
  decide +kernel

theorem step98671 : Forces 13 101 10 [2,4,0,0,1,0,0,5,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step48290 : Forces 13 101 9 [2,4,0,0,1,0,0,5,0,8,7,3] [] Required := by
  refine splitGap ?_ step98666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98667⟩, step98668⟩, True.intro⟩, step98669⟩, step98670⟩, True.intro⟩, step98671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21107 : Forces 13 101 8 [2,4,0,0,1,0,0,5,0,0,7,3] [] Required := by
  refine splitGap ?_ step48284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48285⟩, step48286⟩, True.intro⟩, step48287⟩, step48288⟩, True.intro⟩, step48289⟩, step48290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9647 : Forces 13 101 7 [2,4,0,0,1,0,0,5,0,0,0,3] [] Required := by
  refine splitGap ?_ step21100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21101⟩, step21102⟩, True.intro⟩, step21103⟩, step21104⟩, True.intro⟩, step21105⟩, step21106⟩, step21107⟩, True.intro⟩
  decide +kernel

theorem step3761 : Forces 13 101 6 [2,4,0,0,1,0,0,5,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step9647
  decide +kernel

theorem step21108 : Forces 13 101 8 [2,4,0,0,1,0,0,0,5,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21109 : Forces 13 101 8 [2,4,7,0,1,0,0,0,5,0,0,3] [] Required := by
  refine priced 10002 [(645,p 0xcb262926554c931478c41852082902),(323,p 0xcb262925533c731468a41852082902),(645,p 0x65529492279a318a),(645,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step21110 : Forces 13 101 8 [2,4,0,7,1,0,0,0,5,0,0,3] [] Required := by
  refine priced 9997 [(357,p 0xcb262926554c8314398834618828c2),(357,p 0xcb262926554c831439882c518828c2),(357,p 0xcb2629255344731439882c518820c2),(358,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step21111 : Forces 13 101 8 [2,4,0,0,1,7,0,0,5,0,0,3] [] Required := by
  refine priced 10003 [(586,p 0xcb2629265524e612728f34618830c2),(135,p 0xcb2629265524e612728f34518828c2),(450,p 0xcb262924d11ce60e728b1c318818c2),(90,p 0x3252943c739839ca1c318818c2)] ?_
  decide +kernel

theorem step48291 : Forces 13 101 9 [2,4,0,0,1,0,7,0,5,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48292 : Forces 13 101 9 [2,4,8,0,1,0,7,0,5,0,0,3] [] Required := by
  refine priced 10003 [(455,p 0x659314932520e4c931478c41852082902),(454,p 0x65931492a4a0e44831468a41852082902),(455,p 0x6592d4926420e3c73142908)] ?_
  decide +kernel

theorem step48293 : Forces 13 101 9 [2,4,0,8,1,0,7,0,5,0,0,3] [] Required := by
  refine priced 10003 [(118,p 0x659314932520e4c931441883c718838c2),(79,p 0x6593149324a0e4c8314398834518828c2),(630,p 0x6593149324a0e4c831439882c518828c2),(118,p 0x65931492e4a0e4c831439882c518828c2),(79,p 0x6593149264a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step48294 : Forces 13 101 9 [2,4,0,0,1,8,7,0,5,0,0,3] [] Required := by
  refine priced 10000 [(750,p 0x659314932520e250612828f34618828c2),(83,p 0x1964c524992838b1c318818c2),(334,p 0x6592d4912840b1c318818c2),(166,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step48295 : Forces 13 101 9 [2,4,0,0,1,0,7,8,5,0,0,3] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step48296 : Forces 13 101 9 [2,4,0,0,1,0,7,0,5,8,0,3] [] Required := by
  refine priced 10000 [(417,p 0x64c5a862d264b41c992628f34518828c2),(208,p 0x64c5a862d254a41c890628f34518828c2),(208,p 0x64c5a862d254941c78e628d2c518828c2),(625,p 0x64c5a862d24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98672 : Forces 13 101 10 [2,4,0,0,1,0,7,0,5,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164665 : Forces 13 101 11 [2,4,9,0,1,0,7,0,5,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step164666 : Forces 13 101 11 [2,4,9,10,1,0,7,0,5,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step164667 : Forces 13 101 11 [2,4,9,0,1,10,7,0,5,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step164668 : Forces 13 101 11 [2,4,9,0,1,0,7,10,5,0,8,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step164669 : Forces 13 101 11 [2,4,9,0,1,0,7,0,5,10,8,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step98673 : Forces 13 101 10 [2,4,9,0,1,0,7,0,5,0,8,3] [] Required := by
  refine splitGap ?_ step164665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164666⟩, True.intro⟩, step164667⟩, True.intro⟩, step164668⟩, True.intro⟩, step164669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98674 : Forces 13 101 10 [2,4,0,9,1,0,7,0,5,0,8,3] [] Required := by
  refine priced 9997 [(357,p 0x19314932520e4c8314418834518828c2),(714,p 0x1931492a4a0e44731439882c518828c2),(1072,p 0x14a508420318c),(357,p 0xa5284210)] ?_
  decide +kernel

theorem step98675 : Forces 13 101 10 [2,4,0,0,1,9,7,0,5,0,8,3] [] Required := by
  refine priced 10000 [(714,p 0x193149324a0e250612828f34618828c2),(357,p 0x64c524990838b1c318818c2),(358,p 0x64a524990838b1c318818c2)] ?_
  decide +kernel

theorem step98676 : Forces 13 101 10 [2,4,0,0,1,0,7,9,5,0,8,3] [] Required := by
  refine priced 49 [(2,p 0x19314918a40b51c992628f34618828c2),(1,p 0xc98a48c520990628d2c518828c2),(2,p 0xc98a48c520990628d2c518820c2),(1,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step98677 : Forces 13 101 10 [2,4,0,0,1,0,7,0,5,9,8,3] [] Required := by
  refine priced 10000 [(278,p 0x64b41c890628f2c518828c2),(555,p 0x5c941c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48297 : Forces 13 101 9 [2,4,0,0,1,0,7,0,5,0,8,3] [] Required := by
  refine splitGap ?_ step98672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98673⟩, step98674⟩, True.intro⟩, step98675⟩, True.intro⟩, step98676⟩, True.intro⟩, step98677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21112 : Forces 13 101 8 [2,4,0,0,1,0,7,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step48291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48292⟩, step48293⟩, True.intro⟩, step48294⟩, True.intro⟩, step48295⟩, True.intro⟩, step48296⟩, step48297⟩, True.intro⟩
  decide +kernel

theorem step21113 : Forces 13 101 8 [2,4,0,0,1,0,0,7,5,0,0,3] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step21114 : Forces 13 101 8 [2,4,0,0,1,0,0,0,5,7,0,3] [] Required := by
  refine priced 9999 [(370,p 0xc98b50c5a4caa992628f34518828c2),(371,p 0xc98b50c5a4baa890628d2c518828c2),(370,p 0xc98b50c5a49a278e628d2c318818c2),(370,p 0xc98b50c5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step48298 : Forces 13 101 9 [2,4,0,0,1,0,0,0,5,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step98678 : Forces 13 101 10 [2,4,8,0,1,0,0,0,5,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step98679 : Forces 13 101 10 [2,4,8,9,1,0,0,0,5,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98680 : Forces 13 101 10 [2,4,8,0,1,9,0,0,5,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step251842 : Forces 13 101 12 [2,4,8,0,1,0,9,0,5,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251843 : Forces 13 101 12 [2,4,8,11,1,0,9,0,5,0,7,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step251844 : Forces 13 101 12 [2,4,8,0,1,11,9,0,5,0,7,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step251845 : Forces 13 101 12 [2,4,8,0,1,0,9,11,5,0,7,3] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c5205a8e4c931478a41852082902),(323,p 0xc98a48b520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step251846 : Forces 13 101 12 [2,4,8,0,1,0,9,0,5,11,7,3] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step164670 : Forces 13 101 11 [2,4,8,0,1,0,9,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step251842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251843⟩, True.intro⟩, step251844⟩, True.intro⟩, step251845⟩, True.intro⟩, step251846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98681 : Forces 13 101 10 [2,4,8,0,1,0,9,0,5,0,7,3] [] Required := by
  refine advance 10 12 ?_ step164670
  decide +kernel

theorem step98682 : Forces 13 101 10 [2,4,8,0,1,0,0,9,5,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step98683 : Forces 13 101 10 [2,4,8,0,1,0,0,0,5,9,7,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step48299 : Forces 13 101 9 [2,4,8,0,1,0,0,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step98678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98679⟩, True.intro⟩, step98680⟩, step98681⟩, step98682⟩, True.intro⟩, step98683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48300 : Forces 13 101 9 [2,4,0,8,1,0,0,0,5,0,7,3] [] Required := by
  refine priced 10001 [(857,p 0x3262926534c831439882c518828c2),(286,p 0x3262925533c731439882c518820c2),(143,p 0x54a52479a318a),(285,p 0x1e318c)] ?_
  decide +kernel

theorem step48301 : Forces 13 101 9 [2,4,0,0,1,8,0,0,5,0,7,3] [] Required := by
  refine priced 9997 [(595,p 0x32629265524e612728f34618830c2),(119,p 0x32629265524e612728f34518828c2),(476,p 0x3262924d11ce60e728b1c318818c2),(239,p 0x739c18c6)] ?_
  decide +kernel

theorem step98684 : Forces 13 101 10 [2,4,0,0,1,0,8,0,5,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step251847 : Forces 13 101 12 [2,4,9,0,1,0,8,0,5,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251848 : Forces 13 101 12 [2,4,9,11,1,0,8,0,5,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step431795 : Forces 13 101 15 [2,4,9,0,1,11,8,0,5,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431796 : Forces 13 101 15 [2,4,9,14,1,11,8,0,5,0,7,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step431797 : Forces 13 101 15 [2,4,9,0,1,11,8,14,5,0,7,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step431798 : Forces 13 101 15 [2,4,9,0,1,11,8,0,5,14,7,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step403311 : Forces 13 101 14 [2,4,9,0,1,11,8,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step431795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431797⟩, True.intro⟩, step431798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348154 : Forces 13 101 13 [2,4,9,0,1,11,8,0,5,0,7,3] [] Required := by
  refine advance 1 3 ?_ step403311
  decide +kernel

theorem step251849 : Forces 13 101 12 [2,4,9,0,1,11,8,0,5,0,7,3] [] Required := by
  refine advance 4 6 ?_ step348154
  decide +kernel

theorem step251850 : Forces 13 101 12 [2,4,9,0,1,0,8,11,5,0,7,3] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c5205a8e4c931478a41852082902),(323,p 0xc98a48b520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step251851 : Forces 13 101 12 [2,4,9,0,1,0,8,0,5,11,7,3] [] Required := by
  refine priced 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step164671 : Forces 13 101 11 [2,4,9,0,1,0,8,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step251847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251848⟩, True.intro⟩, step251849⟩, True.intro⟩, step251850⟩, True.intro⟩, step251851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98685 : Forces 13 101 10 [2,4,9,0,1,0,8,0,5,0,7,3] [] Required := by
  refine advance 10 12 ?_ step164671
  decide +kernel

theorem step98686 : Forces 13 101 10 [2,4,0,9,1,0,8,0,5,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98687 : Forces 13 101 10 [2,4,0,0,1,9,8,0,5,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98688 : Forces 13 101 10 [2,4,0,0,1,0,8,9,5,0,7,3] [] Required := by
  refine priced 49 [(2,p 0x19314918a40b51c992628f34618828c2),(1,p 0xc98a48c520990628d2c518828c2),(2,p 0xc98a48c520990628d2c518820c2),(1,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step98689 : Forces 13 101 10 [2,4,0,0,1,0,8,0,5,9,7,3] [] Required := by
  refine priced 10000 [(278,p 0x64b41c890628f2c518828c2),(555,p 0x5c941c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48302 : Forces 13 101 9 [2,4,0,0,1,0,8,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step98684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98685⟩, step98686⟩, True.intro⟩, step98687⟩, True.intro⟩, step98688⟩, True.intro⟩, step98689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48303 : Forces 13 101 9 [2,4,0,0,1,0,0,8,5,0,7,3] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step48304 : Forces 13 101 9 [2,4,0,0,1,0,0,0,5,8,7,3] [] Required := by
  refine priced 10000 [(294,p 0xcaa992628f34518828c2),(294,p 0xba6890628f2c518828c2),(294,p 0xba6890628d2c518828c2),(589,p 0x9a278e628b1c318818c2)] ?_
  decide +kernel

theorem step21115 : Forces 13 101 8 [2,4,0,0,1,0,0,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step48298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48299⟩, step48300⟩, True.intro⟩, step48301⟩, step48302⟩, step48303⟩, True.intro⟩, step48304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9648 : Forces 13 101 7 [2,4,0,0,1,0,0,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step21108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21109⟩, step21110⟩, True.intro⟩, step21111⟩, step21112⟩, step21113⟩, True.intro⟩, step21114⟩, step21115⟩, True.intro⟩
  decide +kernel

theorem step3762 : Forces 13 101 6 [2,4,0,0,1,0,0,0,5,0,0,3] [] Required := by
  refine advance 0 2 ?_ step9648
  decide +kernel

end Pure13L101
