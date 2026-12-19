import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30707 : Forces 14 118 11 [1,3,0,0,0,0,9,7,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step56964 : Forces 14 118 12 [1,3,10,0,0,0,9,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step56965 : Forces 14 118 12 [1,3,10,11,0,0,9,7,0,5,0,6,2] [] Required := by
  refine priced 9998 [(1111,p 0x366ad45ca4a0524e44f18a40a51852882942),(370,p 0x6cd5a8a94940a49c89a2948)] ?_
  decide +kernel

theorem step97793 : Forces 14 118 13 [1,3,10,0,11,0,9,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97794 : Forces 14 118 13 [1,3,10,12,11,0,9,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step175277 : Forces 14 118 16 [1,3,10,0,11,12,9,7,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175278 : Forces 14 118 16 [1,3,10,15,11,12,9,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step185301 : Forces 14 118 18 [1,3,10,0,11,12,9,7,15,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185302 : Forces 14 118 18 [1,3,10,17,11,12,9,7,15,5,0,6,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step185303 : Forces 14 118 18 [1,3,10,0,11,12,9,7,15,5,17,6,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step181755 : Forces 14 118 17 [1,3,10,0,11,12,9,7,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step185301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175279 : Forces 14 118 16 [1,3,10,0,11,12,9,7,15,5,0,6,2] [] Required := by
  refine advance 6 8 ?_ step181755
  decide +kernel

theorem step175280 : Forces 14 118 16 [1,3,10,0,11,12,9,7,0,5,15,6,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step164491 : Forces 14 118 15 [1,3,10,0,11,12,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175279⟩, True.intro⟩, step175280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138912 : Forces 14 118 14 [1,3,10,0,11,12,9,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164491
  decide +kernel

theorem step97795 : Forces 14 118 13 [1,3,10,0,11,12,9,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138912
  decide +kernel

theorem step97796 : Forces 14 118 13 [1,3,10,0,11,0,9,7,12,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831468a41852082902),(555,p 0x6cd5a862d244831468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step97797 : Forces 14 118 13 [1,3,10,0,11,0,9,7,0,5,12,6,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step56966 : Forces 14 118 12 [1,3,10,0,11,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97794⟩, True.intro⟩, step97795⟩, True.intro⟩, True.intro⟩, step97796⟩, True.intro⟩, step97797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56967 : Forces 14 118 12 [1,3,10,0,0,11,9,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58841842082102),(1666,p 0x2529162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step56968 : Forces 14 118 12 [1,3,10,0,0,0,9,7,11,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56969 : Forces 14 118 12 [1,3,10,0,0,0,9,7,0,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30708 : Forces 14 118 11 [1,3,10,0,0,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56965⟩, step56966⟩, step56967⟩, True.intro⟩, True.intro⟩, step56968⟩, True.intro⟩, step56969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56970 : Forces 14 118 12 [1,3,0,10,0,0,9,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step56971 : Forces 14 118 12 [1,3,11,10,0,0,9,7,0,5,0,6,2] [] Required := by
  refine priced 9998 [(1111,p 0x366ad45ca4a0524e44f18a40a51852882942),(370,p 0x6cd5a8a94940a49c89a2948)] ?_
  decide +kernel

theorem step97798 : Forces 14 118 13 [1,3,0,10,11,0,9,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97799 : Forces 14 118 13 [1,3,12,10,11,0,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step97800 : Forces 14 118 13 [1,3,0,10,11,12,9,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step97801 : Forces 14 118 13 [1,3,0,10,11,0,9,7,12,5,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step97802 : Forces 14 118 13 [1,3,0,10,11,0,9,7,0,5,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step56972 : Forces 14 118 12 [1,3,0,10,11,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97799⟩, True.intro⟩, True.intro⟩, step97800⟩, True.intro⟩, True.intro⟩, step97801⟩, True.intro⟩, step97802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97803 : Forces 14 118 13 [1,3,0,10,0,11,9,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97804 : Forces 14 118 13 [1,3,12,10,0,11,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138913 : Forces 14 118 14 [1,3,0,10,12,11,9,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138914 : Forces 14 118 14 [1,3,13,10,12,11,9,7,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138915 : Forces 14 118 14 [1,3,0,10,12,11,9,7,13,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step138916 : Forces 14 118 14 [1,3,0,10,12,11,9,7,0,5,13,6,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step97805 : Forces 14 118 13 [1,3,0,10,12,11,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138915⟩, True.intro⟩, step138916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97806 : Forces 14 118 13 [1,3,0,10,0,11,9,7,12,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97807 : Forces 14 118 13 [1,3,0,10,0,11,9,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56973 : Forces 14 118 12 [1,3,0,10,0,11,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97804⟩, True.intro⟩, step97805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97806⟩, True.intro⟩, step97807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56974 : Forces 14 118 12 [1,3,0,10,0,0,9,7,11,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56975 : Forces 14 118 12 [1,3,0,10,0,0,9,7,0,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30709 : Forces 14 118 11 [1,3,0,10,0,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56971⟩, True.intro⟩, step56972⟩, step56973⟩, True.intro⟩, True.intro⟩, step56974⟩, True.intro⟩, step56975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56976 : Forces 14 118 12 [1,3,0,0,10,0,9,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step97808 : Forces 14 118 13 [1,3,11,0,10,0,9,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97809 : Forces 14 118 13 [1,3,11,12,10,0,9,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step138917 : Forces 14 118 14 [1,3,11,0,10,12,9,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138918 : Forces 14 118 14 [1,3,11,13,10,12,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step185304 : Forces 14 118 18 [1,3,11,0,10,12,9,7,13,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185305 : Forces 14 118 18 [1,3,11,17,10,12,9,7,13,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step185306 : Forces 14 118 18 [1,3,11,0,10,12,9,7,13,5,17,6,2] [] Required := by
  refine collision 7 10 10 13 25 ?_
  decide +kernel

theorem step181756 : Forces 14 118 17 [1,3,11,0,10,12,9,7,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step185304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175281 : Forces 14 118 16 [1,3,11,0,10,12,9,7,13,5,0,6,2] [] Required := by
  refine advance 6 8 ?_ step181756
  decide +kernel

theorem step164492 : Forces 14 118 15 [1,3,11,0,10,12,9,7,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175281
  decide +kernel

theorem step138919 : Forces 14 118 14 [1,3,11,0,10,12,9,7,13,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164492
  decide +kernel

theorem step138920 : Forces 14 118 14 [1,3,11,0,10,12,9,7,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97810 : Forces 14 118 13 [1,3,11,0,10,12,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138919⟩, True.intro⟩, step138920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97811 : Forces 14 118 13 [1,3,11,0,10,0,9,7,12,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad054831468a41852082902),(1,p 0x63182108)] ?_
  decide +kernel

theorem step97812 : Forces 14 118 13 [1,3,11,0,10,0,9,7,0,5,12,6,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step56977 : Forces 14 118 12 [1,3,11,0,10,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97809⟩, True.intro⟩, step97810⟩, True.intro⟩, True.intro⟩, step97811⟩, True.intro⟩, step97812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97813 : Forces 14 118 13 [1,3,0,11,10,0,9,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97814 : Forces 14 118 13 [1,3,12,11,10,0,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step97815 : Forces 14 118 13 [1,3,0,11,10,12,9,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step97816 : Forces 14 118 13 [1,3,0,11,10,0,9,7,12,5,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step138921 : Forces 14 118 14 [1,3,0,11,10,0,9,7,0,5,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step138922 : Forces 14 118 14 [1,3,13,11,10,0,9,7,0,5,12,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step138923 : Forces 14 118 14 [1,3,0,11,10,13,9,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step138924 : Forces 14 118 14 [1,3,0,11,10,0,9,7,13,5,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step97817 : Forces 14 118 13 [1,3,0,11,10,0,9,7,0,5,12,6,2] [] Required := by
  refine splitGap ?_ step138921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138922⟩, True.intro⟩, True.intro⟩, step138923⟩, True.intro⟩, True.intro⟩, step138924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56978 : Forces 14 118 12 [1,3,0,11,10,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97814⟩, True.intro⟩, True.intro⟩, step97815⟩, True.intro⟩, True.intro⟩, step97816⟩, True.intro⟩, step97817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97818 : Forces 14 118 13 [1,3,0,0,10,11,9,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97819 : Forces 14 118 13 [1,3,12,0,10,11,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138925 : Forces 14 118 14 [1,3,0,12,10,11,9,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138926 : Forces 14 118 14 [1,3,13,12,10,11,9,7,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138927 : Forces 14 118 14 [1,3,0,12,10,11,9,7,13,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step138928 : Forces 14 118 14 [1,3,0,12,10,11,9,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97820 : Forces 14 118 13 [1,3,0,12,10,11,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138927⟩, True.intro⟩, step138928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97821 : Forces 14 118 13 [1,3,0,0,10,11,9,7,12,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step97822 : Forces 14 118 13 [1,3,0,0,10,11,9,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56979 : Forces 14 118 12 [1,3,0,0,10,11,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97819⟩, step97820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97821⟩, True.intro⟩, step97822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56980 : Forces 14 118 12 [1,3,0,0,10,0,9,7,11,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56981 : Forces 14 118 12 [1,3,0,0,10,0,9,7,0,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30710 : Forces 14 118 11 [1,3,0,0,10,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56977⟩, step56978⟩, True.intro⟩, step56979⟩, True.intro⟩, True.intro⟩, step56980⟩, True.intro⟩, step56981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56982 : Forces 14 118 12 [1,3,0,0,0,10,9,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step97823 : Forces 14 118 13 [1,3,11,0,0,10,9,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97824 : Forces 14 118 13 [1,3,11,12,0,10,9,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step138929 : Forces 14 118 14 [1,3,11,0,12,10,9,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138930 : Forces 14 118 14 [1,3,11,13,12,10,9,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step185307 : Forces 14 118 18 [1,3,11,0,12,10,9,7,13,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185308 : Forces 14 118 18 [1,3,11,17,12,10,9,7,13,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step185309 : Forces 14 118 18 [1,3,11,0,12,10,9,7,13,5,17,6,2] [] Required := by
  refine collision 7 10 10 13 25 ?_
  decide +kernel

theorem step181757 : Forces 14 118 17 [1,3,11,0,12,10,9,7,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step185307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175282 : Forces 14 118 16 [1,3,11,0,12,10,9,7,13,5,0,6,2] [] Required := by
  refine advance 6 8 ?_ step181757
  decide +kernel

theorem step164493 : Forces 14 118 15 [1,3,11,0,12,10,9,7,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175282
  decide +kernel

theorem step138931 : Forces 14 118 14 [1,3,11,0,12,10,9,7,13,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164493
  decide +kernel

theorem step138932 : Forces 14 118 14 [1,3,11,0,12,10,9,7,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97825 : Forces 14 118 13 [1,3,11,0,12,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138931⟩, True.intro⟩, step138932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97826 : Forces 14 118 13 [1,3,11,0,0,10,9,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step97827 : Forces 14 118 13 [1,3,11,0,0,10,9,7,0,5,12,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x2a525025271e68841842082102),(1428,p 0x1325281a2108)] ?_
  decide +kernel

theorem step56983 : Forces 14 118 12 [1,3,11,0,0,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97824⟩, step97825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97826⟩, True.intro⟩, step97827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97828 : Forces 14 118 13 [1,3,0,11,0,10,9,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97829 : Forces 14 118 13 [1,3,12,11,0,10,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138933 : Forces 14 118 14 [1,3,0,11,12,10,9,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138934 : Forces 14 118 14 [1,3,13,11,12,10,9,7,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138935 : Forces 14 118 14 [1,3,0,11,12,10,9,7,13,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138936 : Forces 14 118 14 [1,3,0,11,12,10,9,7,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97830 : Forces 14 118 13 [1,3,0,11,12,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138935⟩, True.intro⟩, step138936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97831 : Forces 14 118 13 [1,3,0,11,0,10,9,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step97832 : Forces 14 118 13 [1,3,0,11,0,10,9,7,0,5,12,6,2] [] Required := by
  refine priced 5001 [(111,p 0x6cd4a05a4e29262241482c518828c2),(667,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step56984 : Forces 14 118 12 [1,3,0,11,0,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97829⟩, True.intro⟩, step97830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97831⟩, True.intro⟩, step97832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97833 : Forces 14 118 13 [1,3,0,0,11,10,9,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97834 : Forces 14 118 13 [1,3,12,0,11,10,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138937 : Forces 14 118 14 [1,3,0,12,11,10,9,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138938 : Forces 14 118 14 [1,3,13,12,11,10,9,7,0,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138939 : Forces 14 118 14 [1,3,0,12,11,10,9,7,13,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138940 : Forces 14 118 14 [1,3,0,12,11,10,9,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97835 : Forces 14 118 13 [1,3,0,12,11,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138939⟩, True.intro⟩, step138940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97836 : Forces 14 118 13 [1,3,0,0,11,10,9,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step97837 : Forces 14 118 13 [1,3,0,0,11,10,9,7,0,5,12,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step56985 : Forces 14 118 12 [1,3,0,0,11,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97834⟩, step97835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97836⟩, True.intro⟩, step97837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56986 : Forces 14 118 12 [1,3,0,0,0,10,9,7,11,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56987 : Forces 14 118 12 [1,3,0,0,0,10,9,7,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30711 : Forces 14 118 11 [1,3,0,0,0,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56983⟩, step56984⟩, step56985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56986⟩, True.intro⟩, step56987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30712 : Forces 14 118 11 [1,3,0,0,0,0,9,7,10,5,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step30713 : Forces 14 118 11 [1,3,0,0,0,0,9,7,0,5,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step16606 : Forces 14 118 10 [1,3,0,0,0,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30708⟩, step30709⟩, step30710⟩, step30711⟩, True.intro⟩, True.intro⟩, step30712⟩, True.intro⟩, step30713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16607 : Forces 14 118 10 [1,3,0,0,0,0,0,7,9,5,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xd9ab50d5a46ad05d54cf34618830c2),(1,p 0xd9ab50d5a46ad055544d34518828c2),(1,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step16608 : Forces 14 118 10 [1,3,0,0,0,0,0,7,0,5,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e52504d13cd24418820c2)] ?_
  decide +kernel

theorem step3406 : Forces 14 118 8 [1,3,0,0,0,0,0,0,7,5,0,6,2] [] Required := by
  refine priced 9997 [(204,p 0x1b356a1ab49b5554cf34618830c2),(204,p 0x1b356a1ab49755544f34518828c2),(408,p 0x1b356a1ab4955533cd2c518828c2),(204,p 0x1b356a1ab4955533cd2c418820c2),(409,p 0xf34529418c6)] ?_
  decide +kernel

theorem step3407 : Forces 14 118 8 [1,3,0,0,0,0,0,0,0,5,7,6,2] [] Required := by
  refine priced 10000 [(189,p 0x6db5d344f34518828c2),(188,p 0x6d755344f34518828c2),(189,p 0x6d755144f2c518828c2),(1132,p 0x55344f34b24318818c2),(566,p 0x111ce7162108)] ?_
  decide +kernel

theorem step1520 : Forces 14 118 7 [1,3,0,0,0,0,0,0,0,0,5,0,2] [6] Required := by
  refine priced 58 [(4,p 0xd9ac59b6d755344f34518828c2),(2,p 0xd9ac59b5554d13cd24418820c2),(2,p 0xd9ac5954d344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1521 : Forces 14 118 7 [1,3,6,0,0,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 50 [(3,p 0x6cd62cdb2ba69a268c41852082902),(3,p 0x6cd62ccae9a689e58841842082102),(1,p 0x6cd62cbaa9a279a58841842082102),(5,p 0x358c2a9a279a294a)] ?_
  decide +kernel

theorem step3408 : Forces 14 118 8 [1,3,0,6,0,0,0,0,0,0,5,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6baa9a2394834518828c2),(2,p 0x6cd62cdaaaa689e314824418820c2),(2,p 0x1b358b2a9a689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3409 : Forces 14 118 8 [1,3,7,6,0,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x366b166db5d54d11ca40c51852882942),(62,p 0x366b166d75534511ca40a51852882942),(27,p 0x366b166d755344f18a40a51852882942),(418,p 0x6cd62cdaeaa689e3148),(27,p 0x6cd62cdae9a679e3148),(10,p 0x6cd62cca69a279a3148),(99,p 0x6cd62cba69a279a2948),(275,p 0x1b358b2a9a689e314a),(89,p 0x1b358b2a9a689a314a),(10,p 0x1b358b2a9a289a294a),(179,p 0x6cd62c9a279a294a)] ?_
  decide +kernel

theorem step3410 : Forces 14 118 8 [1,3,0,6,7,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(92,p 0x366b166db5d54c9314418834618830c2),(642,p 0x366b166db5d54c8314398834518828c2),(275,p 0x366b166d755344831439882c518828c2),(92,p 0x358c2689e318c),(92,p 0xd6309a239ce),(91,p 0x358c2239ce)] ?_
  decide +kernel

end Pure14L118
