import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step68536 : Forces 13 101 10 [1,3,0,0,5,0,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step125160 : Forces 13 101 11 [1,3,9,0,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step125161 : Forces 13 101 11 [1,3,9,10,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step125162 : Forces 13 101 11 [1,3,9,0,5,10,0,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step199130 : Forces 13 101 12 [1,3,9,0,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step199131 : Forces 13 101 12 [1,3,9,11,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step199132 : Forces 13 101 12 [1,3,9,0,5,11,10,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step414002 : Forces 13 101 15 [1,3,9,0,5,0,10,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step414003 : Forces 13 101 15 [1,3,9,14,5,0,10,7,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step436360 : Forces 13 101 16 [1,3,9,0,5,14,10,7,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436361 : Forces 13 101 16 [1,3,9,15,5,14,10,7,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step445906 : Forces 13 101 17 [1,3,9,0,5,14,10,7,11,15,6,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step445907 : Forces 13 101 17 [1,3,9,16,5,14,10,7,11,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step436362 : Forces 13 101 16 [1,3,9,0,5,14,10,7,11,15,6,2] [] Required := by
  refine splitGap ?_ step445906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414004 : Forces 13 101 15 [1,3,9,0,5,14,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step436360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436363 : Forces 13 101 16 [1,3,9,0,5,0,10,7,11,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436364 : Forces 13 101 16 [1,3,9,15,5,0,10,7,11,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step436365 : Forces 13 101 16 [1,3,9,0,5,15,10,7,11,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step414005 : Forces 13 101 15 [1,3,9,0,5,0,10,7,11,14,6,2] [] Required := by
  refine splitGap ?_ step436363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436364⟩, True.intro⟩, step436365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368712 : Forces 13 101 14 [1,3,9,0,5,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step414002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414003⟩, True.intro⟩, step414004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288900 : Forces 13 101 13 [1,3,9,0,5,0,10,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step368712
  decide +kernel

theorem step199133 : Forces 13 101 12 [1,3,9,0,5,0,10,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step288900
  decide +kernel

theorem step199134 : Forces 13 101 12 [1,3,9,0,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step125163 : Forces 13 101 11 [1,3,9,0,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step199130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199131⟩, True.intro⟩, step199132⟩, True.intro⟩, True.intro⟩, step199133⟩, step199134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199135 : Forces 13 101 12 [1,3,9,0,5,0,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step199136 : Forces 13 101 12 [1,3,9,11,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step199137 : Forces 13 101 12 [1,3,9,0,5,11,0,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step414006 : Forces 13 101 15 [1,3,9,0,5,0,11,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step414007 : Forces 13 101 15 [1,3,9,14,5,0,11,7,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step436366 : Forces 13 101 16 [1,3,9,0,5,14,11,7,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436367 : Forces 13 101 16 [1,3,9,15,5,14,11,7,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step436368 : Forces 13 101 16 [1,3,9,0,5,14,11,7,10,15,6,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step414008 : Forces 13 101 15 [1,3,9,0,5,14,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step436366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436369 : Forces 13 101 16 [1,3,9,0,5,0,11,7,10,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436370 : Forces 13 101 16 [1,3,9,15,5,0,11,7,10,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step436371 : Forces 13 101 16 [1,3,9,0,5,15,11,7,10,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step414009 : Forces 13 101 15 [1,3,9,0,5,0,11,7,10,14,6,2] [] Required := by
  refine splitGap ?_ step436369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436370⟩, True.intro⟩, step436371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368713 : Forces 13 101 14 [1,3,9,0,5,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step414006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414007⟩, True.intro⟩, step414008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288901 : Forces 13 101 13 [1,3,9,0,5,0,11,7,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step368713
  decide +kernel

theorem step199138 : Forces 13 101 12 [1,3,9,0,5,0,11,7,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step288901
  decide +kernel

theorem step199139 : Forces 13 101 12 [1,3,9,0,5,0,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125164 : Forces 13 101 11 [1,3,9,0,5,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step199135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199136⟩, True.intro⟩, step199137⟩, step199138⟩, True.intro⟩, True.intro⟩, step199139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125165 : Forces 13 101 11 [1,3,9,0,5,0,0,7,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step68537 : Forces 13 101 10 [1,3,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step125160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125161⟩, True.intro⟩, step125162⟩, step125163⟩, True.intro⟩, step125164⟩, step125165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125166 : Forces 13 101 11 [1,3,0,9,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step125167 : Forces 13 101 11 [1,3,10,9,5,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step199140 : Forces 13 101 12 [1,3,0,9,5,10,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step199141 : Forces 13 101 12 [1,3,11,9,5,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step288902 : Forces 13 101 13 [1,3,0,9,5,10,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288903 : Forces 13 101 13 [1,3,12,9,5,10,11,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step368714 : Forces 13 101 14 [1,3,0,9,5,10,11,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368715 : Forces 13 101 14 [1,3,13,9,5,10,11,7,12,0,6,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step368716 : Forces 13 101 14 [1,3,0,9,5,10,11,7,12,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288904 : Forces 13 101 13 [1,3,0,9,5,10,11,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step368714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288905 : Forces 13 101 13 [1,3,0,9,5,10,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199142 : Forces 13 101 12 [1,3,0,9,5,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step288902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288904⟩, step288905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288906 : Forces 13 101 13 [1,3,0,9,5,10,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288907 : Forces 13 101 13 [1,3,12,9,5,10,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step368717 : Forces 13 101 14 [1,3,0,9,5,10,12,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368718 : Forces 13 101 14 [1,3,13,9,5,10,12,7,11,0,6,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step368719 : Forces 13 101 14 [1,3,0,9,5,10,12,7,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288908 : Forces 13 101 13 [1,3,0,9,5,10,12,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step368717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288909 : Forces 13 101 13 [1,3,0,9,5,10,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199143 : Forces 13 101 12 [1,3,0,9,5,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step288906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288908⟩, True.intro⟩, True.intro⟩, step288909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288910 : Forces 13 101 13 [1,3,0,9,5,10,0,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288911 : Forces 13 101 13 [1,3,12,9,5,10,0,7,0,11,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288912 : Forces 13 101 13 [1,3,0,9,5,10,12,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step288913 : Forces 13 101 13 [1,3,0,9,5,10,0,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199144 : Forces 13 101 12 [1,3,0,9,5,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step288910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288912⟩, True.intro⟩, step288913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125168 : Forces 13 101 11 [1,3,0,9,5,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step199140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199142⟩, True.intro⟩, step199143⟩, step199144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199145 : Forces 13 101 12 [1,3,0,9,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step199146 : Forces 13 101 12 [1,3,11,9,5,0,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step288914 : Forces 13 101 13 [1,3,0,9,5,11,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288915 : Forces 13 101 13 [1,3,12,9,5,11,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step368720 : Forces 13 101 14 [1,3,0,9,5,11,10,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368721 : Forces 13 101 14 [1,3,13,9,5,11,10,7,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step368722 : Forces 13 101 14 [1,3,0,9,5,11,10,7,12,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288916 : Forces 13 101 13 [1,3,0,9,5,11,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step368720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368723 : Forces 13 101 14 [1,3,0,9,5,11,10,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step368724 : Forces 13 101 14 [1,3,13,9,5,11,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step368725 : Forces 13 101 14 [1,3,0,9,5,11,10,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step288917 : Forces 13 101 13 [1,3,0,9,5,11,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step368723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199147 : Forces 13 101 12 [1,3,0,9,5,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step288914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288916⟩, step288917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288918 : Forces 13 101 13 [1,3,0,9,5,0,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368726 : Forces 13 101 14 [1,3,12,9,5,0,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step368727 : Forces 13 101 14 [1,3,12,9,5,13,10,7,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step368728 : Forces 13 101 14 [1,3,12,9,5,0,10,7,11,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step288919 : Forces 13 101 13 [1,3,12,9,5,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step368726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288920 : Forces 13 101 13 [1,3,0,9,5,12,10,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step288921 : Forces 13 101 13 [1,3,0,9,5,0,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199148 : Forces 13 101 12 [1,3,0,9,5,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step288918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288919⟩, True.intro⟩, True.intro⟩, step288920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199149 : Forces 13 101 12 [1,3,0,9,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step125169 : Forces 13 101 11 [1,3,0,9,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step199145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199146⟩, True.intro⟩, True.intro⟩, step199147⟩, True.intro⟩, True.intro⟩, step199148⟩, step199149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199150 : Forces 13 101 12 [1,3,0,9,5,0,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step199151 : Forces 13 101 12 [1,3,11,9,5,0,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step288922 : Forces 13 101 13 [1,3,0,9,5,11,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288923 : Forces 13 101 13 [1,3,12,9,5,11,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step368729 : Forces 13 101 14 [1,3,0,9,5,11,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368730 : Forces 13 101 14 [1,3,13,9,5,11,12,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step368731 : Forces 13 101 14 [1,3,0,9,5,11,12,7,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288924 : Forces 13 101 13 [1,3,0,9,5,11,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step368729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368732 : Forces 13 101 14 [1,3,0,9,5,11,0,7,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step368733 : Forces 13 101 14 [1,3,13,9,5,11,0,7,10,12,6,2] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step368734 : Forces 13 101 14 [1,3,0,9,5,11,13,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step288925 : Forces 13 101 13 [1,3,0,9,5,11,0,7,10,12,6,2] [] Required := by
  refine splitGap ?_ step368732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199152 : Forces 13 101 12 [1,3,0,9,5,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step288922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288924⟩, True.intro⟩, True.intro⟩, step288925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288926 : Forces 13 101 13 [1,3,0,9,5,0,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368735 : Forces 13 101 14 [1,3,12,9,5,0,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step368736 : Forces 13 101 14 [1,3,12,9,5,13,11,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step368737 : Forces 13 101 14 [1,3,12,9,5,0,11,7,10,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step288927 : Forces 13 101 13 [1,3,12,9,5,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step368735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288928 : Forces 13 101 13 [1,3,0,9,5,12,11,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step288929 : Forces 13 101 13 [1,3,0,9,5,0,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199153 : Forces 13 101 12 [1,3,0,9,5,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step288926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288927⟩, True.intro⟩, True.intro⟩, step288928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199154 : Forces 13 101 12 [1,3,0,9,5,0,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125170 : Forces 13 101 11 [1,3,0,9,5,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step199150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199151⟩, True.intro⟩, True.intro⟩, step199152⟩, step199153⟩, True.intro⟩, True.intro⟩, step199154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199155 : Forces 13 101 12 [1,3,0,9,5,0,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step199156 : Forces 13 101 12 [1,3,11,9,5,0,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step199157 : Forces 13 101 12 [1,3,0,9,5,11,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step199158 : Forces 13 101 12 [1,3,0,9,5,0,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step199159 : Forces 13 101 12 [1,3,0,9,5,0,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step125171 : Forces 13 101 11 [1,3,0,9,5,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step199155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199156⟩, True.intro⟩, True.intro⟩, step199157⟩, step199158⟩, True.intro⟩, step199159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68538 : Forces 13 101 10 [1,3,0,9,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step125166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125167⟩, True.intro⟩, True.intro⟩, step125168⟩, step125169⟩, True.intro⟩, step125170⟩, step125171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125172 : Forces 13 101 11 [1,3,0,0,5,9,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step125173 : Forces 13 101 11 [1,3,10,0,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step199160 : Forces 13 101 12 [1,3,0,10,5,9,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step199161 : Forces 13 101 12 [1,3,11,10,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step288930 : Forces 13 101 13 [1,3,0,10,5,9,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288931 : Forces 13 101 13 [1,3,12,10,5,9,11,7,0,0,6,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step368738 : Forces 13 101 14 [1,3,0,10,5,9,11,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368739 : Forces 13 101 14 [1,3,13,10,5,9,11,7,12,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step368740 : Forces 13 101 14 [1,3,0,10,5,9,11,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288932 : Forces 13 101 13 [1,3,0,10,5,9,11,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step368738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288933 : Forces 13 101 13 [1,3,0,10,5,9,11,7,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step199162 : Forces 13 101 12 [1,3,0,10,5,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step288930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288932⟩, step288933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288934 : Forces 13 101 13 [1,3,0,10,5,9,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288935 : Forces 13 101 13 [1,3,12,10,5,9,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step368741 : Forces 13 101 14 [1,3,0,10,5,9,12,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368742 : Forces 13 101 14 [1,3,13,10,5,9,12,7,11,0,6,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step368743 : Forces 13 101 14 [1,3,0,10,5,9,12,7,11,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288936 : Forces 13 101 13 [1,3,0,10,5,9,12,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step368741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288937 : Forces 13 101 13 [1,3,0,10,5,9,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199163 : Forces 13 101 12 [1,3,0,10,5,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step288934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288936⟩, True.intro⟩, True.intro⟩, step288937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288938 : Forces 13 101 13 [1,3,0,10,5,9,0,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288939 : Forces 13 101 13 [1,3,12,10,5,9,0,7,0,11,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288940 : Forces 13 101 13 [1,3,0,10,5,9,12,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step288941 : Forces 13 101 13 [1,3,0,10,5,9,0,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199164 : Forces 13 101 12 [1,3,0,10,5,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step288938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288940⟩, True.intro⟩, step288941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125174 : Forces 13 101 11 [1,3,0,10,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step199160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199162⟩, True.intro⟩, step199163⟩, step199164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199165 : Forces 13 101 12 [1,3,0,0,5,9,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step199166 : Forces 13 101 12 [1,3,11,0,5,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step288942 : Forces 13 101 13 [1,3,0,11,5,9,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288943 : Forces 13 101 13 [1,3,12,11,5,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step288944 : Forces 13 101 13 [1,3,0,11,5,9,10,7,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step368744 : Forces 13 101 14 [1,3,0,11,5,9,10,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step368745 : Forces 13 101 14 [1,3,13,11,5,9,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step368746 : Forces 13 101 14 [1,3,0,11,5,9,10,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step288945 : Forces 13 101 13 [1,3,0,11,5,9,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step368744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199167 : Forces 13 101 12 [1,3,0,11,5,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step288942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288944⟩, step288945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288946 : Forces 13 101 13 [1,3,0,0,5,9,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368747 : Forces 13 101 14 [1,3,12,0,5,9,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step368748 : Forces 13 101 14 [1,3,12,13,5,9,10,7,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step368749 : Forces 13 101 14 [1,3,12,0,5,9,10,7,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step288947 : Forces 13 101 13 [1,3,12,0,5,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step368747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288948 : Forces 13 101 13 [1,3,0,12,5,9,10,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288949 : Forces 13 101 13 [1,3,0,0,5,9,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199168 : Forces 13 101 12 [1,3,0,0,5,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step288946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288947⟩, step288948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199169 : Forces 13 101 12 [1,3,0,0,5,9,10,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step125175 : Forces 13 101 11 [1,3,0,0,5,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step199165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199166⟩, step199167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199168⟩, step199169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199170 : Forces 13 101 12 [1,3,0,0,5,9,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step199171 : Forces 13 101 12 [1,3,11,0,5,9,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step288950 : Forces 13 101 13 [1,3,0,11,5,9,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288951 : Forces 13 101 13 [1,3,12,11,5,9,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step368750 : Forces 13 101 14 [1,3,0,11,5,9,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368751 : Forces 13 101 14 [1,3,13,11,5,9,12,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step368752 : Forces 13 101 14 [1,3,0,11,5,9,12,7,10,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288952 : Forces 13 101 13 [1,3,0,11,5,9,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step368750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368753 : Forces 13 101 14 [1,3,0,11,5,9,0,7,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step368754 : Forces 13 101 14 [1,3,13,11,5,9,0,7,10,12,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step368755 : Forces 13 101 14 [1,3,0,11,5,9,13,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step288953 : Forces 13 101 13 [1,3,0,11,5,9,0,7,10,12,6,2] [] Required := by
  refine splitGap ?_ step368753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199172 : Forces 13 101 12 [1,3,0,11,5,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step288950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288952⟩, True.intro⟩, True.intro⟩, step288953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288954 : Forces 13 101 13 [1,3,0,0,5,9,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368756 : Forces 13 101 14 [1,3,12,0,5,9,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step368757 : Forces 13 101 14 [1,3,12,13,5,9,11,7,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step368758 : Forces 13 101 14 [1,3,12,0,5,9,11,7,10,13,6,2] [] Required := by
  refine priced 2 [(2,p 0x2108)] ?_
  decide +kernel

theorem step288955 : Forces 13 101 13 [1,3,12,0,5,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step368756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288956 : Forces 13 101 13 [1,3,0,12,5,9,11,7,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step288957 : Forces 13 101 13 [1,3,0,0,5,9,11,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step199173 : Forces 13 101 12 [1,3,0,0,5,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step288954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288955⟩, step288956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199174 : Forces 13 101 12 [1,3,0,0,5,9,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125176 : Forces 13 101 11 [1,3,0,0,5,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step199170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199171⟩, step199172⟩, True.intro⟩, True.intro⟩, step199173⟩, True.intro⟩, True.intro⟩, step199174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199175 : Forces 13 101 12 [1,3,0,0,5,9,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step199176 : Forces 13 101 12 [1,3,11,0,5,9,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step199177 : Forces 13 101 12 [1,3,0,11,5,9,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step199178 : Forces 13 101 12 [1,3,0,0,5,9,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step199179 : Forces 13 101 12 [1,3,0,0,5,9,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step125177 : Forces 13 101 11 [1,3,0,0,5,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step199175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199176⟩, step199177⟩, True.intro⟩, True.intro⟩, step199178⟩, True.intro⟩, step199179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68539 : Forces 13 101 10 [1,3,0,0,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step125172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125173⟩, step125174⟩, True.intro⟩, True.intro⟩, step125175⟩, True.intro⟩, step125176⟩, step125177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125178 : Forces 13 101 11 [1,3,0,0,5,0,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step199180 : Forces 13 101 12 [1,3,10,0,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step199181 : Forces 13 101 12 [1,3,10,11,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step199182 : Forces 13 101 12 [1,3,10,0,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step288958 : Forces 13 101 13 [1,3,10,0,5,0,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288959 : Forces 13 101 13 [1,3,10,12,5,0,9,7,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step436372 : Forces 13 101 16 [1,3,10,0,5,12,9,7,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436373 : Forces 13 101 16 [1,3,10,15,5,12,9,7,11,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step436374 : Forces 13 101 16 [1,3,10,0,5,12,9,7,11,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step414010 : Forces 13 101 15 [1,3,10,0,5,12,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step436372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368759 : Forces 13 101 14 [1,3,10,0,5,12,9,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step414010
  decide +kernel

theorem step288960 : Forces 13 101 13 [1,3,10,0,5,12,9,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step368759
  decide +kernel

theorem step288961 : Forces 13 101 13 [1,3,10,0,5,0,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199183 : Forces 13 101 12 [1,3,10,0,5,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step288958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288959⟩, True.intro⟩, step288960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288962 : Forces 13 101 13 [1,3,10,0,5,0,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step288963 : Forces 13 101 13 [1,3,10,12,5,0,9,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step288964 : Forces 13 101 13 [1,3,10,0,5,12,9,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step288965 : Forces 13 101 13 [1,3,10,0,5,0,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199184 : Forces 13 101 12 [1,3,10,0,5,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step288962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288963⟩, True.intro⟩, step288964⟩, True.intro⟩, True.intro⟩, step288965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125179 : Forces 13 101 11 [1,3,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step199180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199181⟩, True.intro⟩, step199182⟩, True.intro⟩, True.intro⟩, step199183⟩, step199184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199185 : Forces 13 101 12 [1,3,0,10,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step199186 : Forces 13 101 12 [1,3,11,10,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step199187 : Forces 13 101 12 [1,3,0,10,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step288966 : Forces 13 101 13 [1,3,0,10,5,0,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288967 : Forces 13 101 13 [1,3,12,10,5,0,9,7,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step288968 : Forces 13 101 13 [1,3,0,10,5,12,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step288969 : Forces 13 101 13 [1,3,0,10,5,0,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199188 : Forces 13 101 12 [1,3,0,10,5,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step288966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288967⟩, True.intro⟩, True.intro⟩, step288968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288970 : Forces 13 101 13 [1,3,0,10,5,0,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288971 : Forces 13 101 13 [1,3,12,10,5,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step288972 : Forces 13 101 13 [1,3,0,10,5,12,9,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step288973 : Forces 13 101 13 [1,3,0,10,5,0,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199189 : Forces 13 101 12 [1,3,0,10,5,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step288970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288971⟩, True.intro⟩, True.intro⟩, step288972⟩, True.intro⟩, True.intro⟩, step288973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125180 : Forces 13 101 11 [1,3,0,10,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step199185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199186⟩, True.intro⟩, True.intro⟩, step199187⟩, True.intro⟩, True.intro⟩, step199188⟩, step199189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199190 : Forces 13 101 12 [1,3,0,0,5,10,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step199191 : Forces 13 101 12 [1,3,11,0,5,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step199192 : Forces 13 101 12 [1,3,0,11,5,10,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step288974 : Forces 13 101 13 [1,3,0,0,5,10,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288975 : Forces 13 101 13 [1,3,12,0,5,10,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step288976 : Forces 13 101 13 [1,3,0,12,5,10,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step288977 : Forces 13 101 13 [1,3,0,0,5,10,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199193 : Forces 13 101 12 [1,3,0,0,5,10,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step288974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288975⟩, step288976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199194 : Forces 13 101 12 [1,3,0,0,5,10,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step125181 : Forces 13 101 11 [1,3,0,0,5,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step199190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199191⟩, step199192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199193⟩, step199194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199195 : Forces 13 101 12 [1,3,0,0,5,0,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step288978 : Forces 13 101 13 [1,3,11,0,5,0,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288979 : Forces 13 101 13 [1,3,11,12,5,0,9,7,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step288980 : Forces 13 101 13 [1,3,11,0,5,12,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step368760 : Forces 13 101 14 [1,3,11,0,5,0,9,7,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step368761 : Forces 13 101 14 [1,3,11,13,5,0,9,7,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step368762 : Forces 13 101 14 [1,3,11,0,5,13,9,7,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step288981 : Forces 13 101 13 [1,3,11,0,5,0,9,7,10,12,6,2] [] Required := by
  refine splitGap ?_ step368760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368761⟩, True.intro⟩, step368762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199196 : Forces 13 101 12 [1,3,11,0,5,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step288978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288979⟩, True.intro⟩, step288980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199197 : Forces 13 101 12 [1,3,0,11,5,0,9,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step199198 : Forces 13 101 12 [1,3,0,0,5,11,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step199199 : Forces 13 101 12 [1,3,0,0,5,0,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125182 : Forces 13 101 11 [1,3,0,0,5,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step199195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199196⟩, step199197⟩, True.intro⟩, step199198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125183 : Forces 13 101 11 [1,3,0,0,5,0,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step68540 : Forces 13 101 10 [1,3,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step125178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125179⟩, step125180⟩, True.intro⟩, step125181⟩, True.intro⟩, True.intro⟩, step125182⟩, step125183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125184 : Forces 13 101 11 [1,3,0,0,5,0,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step199200 : Forces 13 101 12 [1,3,10,0,5,0,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step199201 : Forces 13 101 12 [1,3,10,11,5,0,0,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step199202 : Forces 13 101 12 [1,3,10,0,5,11,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step288982 : Forces 13 101 13 [1,3,10,0,5,0,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288983 : Forces 13 101 13 [1,3,10,12,5,0,11,7,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step436375 : Forces 13 101 16 [1,3,10,0,5,12,11,7,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436376 : Forces 13 101 16 [1,3,10,15,5,12,11,7,9,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step436377 : Forces 13 101 16 [1,3,10,0,5,12,11,7,9,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step414011 : Forces 13 101 15 [1,3,10,0,5,12,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step436375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368763 : Forces 13 101 14 [1,3,10,0,5,12,11,7,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step414011
  decide +kernel

theorem step288984 : Forces 13 101 13 [1,3,10,0,5,12,11,7,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step368763
  decide +kernel

theorem step288985 : Forces 13 101 13 [1,3,10,0,5,0,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199203 : Forces 13 101 12 [1,3,10,0,5,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step288982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288983⟩, True.intro⟩, step288984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199204 : Forces 13 101 12 [1,3,10,0,5,0,0,7,9,11,6,2] [] Required := by
  refine priced 9998 [(833,p 0x1344731468a41852082902),(2500,p 0x113463142108)] ?_
  decide +kernel

theorem step125185 : Forces 13 101 11 [1,3,10,0,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step199200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199201⟩, True.intro⟩, step199202⟩, step199203⟩, True.intro⟩, True.intro⟩, step199204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199205 : Forces 13 101 12 [1,3,0,10,5,0,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step199206 : Forces 13 101 12 [1,3,11,10,5,0,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step199207 : Forces 13 101 12 [1,3,0,10,5,11,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step288986 : Forces 13 101 13 [1,3,0,10,5,0,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288987 : Forces 13 101 13 [1,3,12,10,5,0,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step288988 : Forces 13 101 13 [1,3,0,10,5,12,11,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step288989 : Forces 13 101 13 [1,3,0,10,5,0,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199208 : Forces 13 101 12 [1,3,0,10,5,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step288986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288987⟩, True.intro⟩, True.intro⟩, step288988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288990 : Forces 13 101 13 [1,3,0,10,5,0,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step288991 : Forces 13 101 13 [1,3,12,10,5,0,0,7,9,11,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step288992 : Forces 13 101 13 [1,3,0,10,5,12,0,7,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step288993 : Forces 13 101 13 [1,3,0,10,5,0,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step199209 : Forces 13 101 12 [1,3,0,10,5,0,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step288990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288991⟩, True.intro⟩, True.intro⟩, step288992⟩, step288993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125186 : Forces 13 101 11 [1,3,0,10,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step199205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199206⟩, True.intro⟩, True.intro⟩, step199207⟩, step199208⟩, True.intro⟩, True.intro⟩, step199209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199210 : Forces 13 101 12 [1,3,0,0,5,10,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step199211 : Forces 13 101 12 [1,3,11,0,5,10,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step199212 : Forces 13 101 12 [1,3,0,11,5,10,0,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step288994 : Forces 13 101 13 [1,3,0,0,5,10,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288995 : Forces 13 101 13 [1,3,12,0,5,10,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step288996 : Forces 13 101 13 [1,3,0,12,5,10,11,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step288997 : Forces 13 101 13 [1,3,0,0,5,10,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199213 : Forces 13 101 12 [1,3,0,0,5,10,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step288994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288995⟩, step288996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288998 : Forces 13 101 13 [1,3,0,0,5,10,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step288999 : Forces 13 101 13 [1,3,12,0,5,10,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step289000 : Forces 13 101 13 [1,3,0,12,5,10,0,7,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step289001 : Forces 13 101 13 [1,3,0,0,5,10,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step199214 : Forces 13 101 12 [1,3,0,0,5,10,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step288998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288999⟩, step289000⟩, True.intro⟩, True.intro⟩, step289001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125187 : Forces 13 101 11 [1,3,0,0,5,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step199210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199211⟩, step199212⟩, True.intro⟩, True.intro⟩, step199213⟩, True.intro⟩, True.intro⟩, step199214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199215 : Forces 13 101 12 [1,3,0,0,5,0,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step289002 : Forces 13 101 13 [1,3,11,0,5,0,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step289003 : Forces 13 101 13 [1,3,11,12,5,0,10,7,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step289004 : Forces 13 101 13 [1,3,11,0,5,12,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step368764 : Forces 13 101 14 [1,3,11,0,5,0,10,7,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step368765 : Forces 13 101 14 [1,3,11,13,5,0,10,7,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step368766 : Forces 13 101 14 [1,3,11,0,5,13,10,7,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step289005 : Forces 13 101 13 [1,3,11,0,5,0,10,7,9,12,6,2] [] Required := by
  refine splitGap ?_ step368764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368765⟩, True.intro⟩, step368766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199216 : Forces 13 101 12 [1,3,11,0,5,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step289002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289003⟩, True.intro⟩, step289004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199217 : Forces 13 101 12 [1,3,0,11,5,0,10,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step199218 : Forces 13 101 12 [1,3,0,0,5,11,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step199219 : Forces 13 101 12 [1,3,0,0,5,0,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step125188 : Forces 13 101 11 [1,3,0,0,5,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step199215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199216⟩, step199217⟩, True.intro⟩, step199218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125189 : Forces 13 101 11 [1,3,0,0,5,0,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step68541 : Forces 13 101 10 [1,3,0,0,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step125184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125185⟩, step125186⟩, True.intro⟩, step125187⟩, step125188⟩, True.intro⟩, True.intro⟩, step125189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125190 : Forces 13 101 11 [1,3,0,0,5,0,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step125191 : Forces 13 101 11 [1,3,10,0,5,0,0,7,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step125192 : Forces 13 101 11 [1,3,0,10,5,0,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step125193 : Forces 13 101 11 [1,3,0,0,5,10,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step125194 : Forces 13 101 11 [1,3,0,0,5,0,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step125195 : Forces 13 101 11 [1,3,0,0,5,0,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step68542 : Forces 13 101 10 [1,3,0,0,5,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step125190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125191⟩, step125192⟩, True.intro⟩, step125193⟩, step125194⟩, True.intro⟩, step125195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32180 : Forces 13 101 9 [1,3,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step68536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68537⟩, step68538⟩, True.intro⟩, step68539⟩, step68540⟩, True.intro⟩, step68541⟩, step68542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14440 : Forces 13 101 8 [1,3,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32180
  decide +kernel

end Pure13L101
