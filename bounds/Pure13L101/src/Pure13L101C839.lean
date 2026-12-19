import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step68550 : Forces 13 101 10 [1,3,0,0,5,0,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step68551 : Forces 13 101 10 [1,3,9,0,5,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step125232 : Forces 13 101 11 [1,3,0,9,5,0,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step125233 : Forces 13 101 11 [1,3,10,9,5,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step125234 : Forces 13 101 11 [1,3,0,9,5,10,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step199320 : Forces 13 101 12 [1,3,0,9,5,0,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step199321 : Forces 13 101 12 [1,3,11,9,5,0,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step199322 : Forces 13 101 12 [1,3,0,9,5,11,10,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step289142 : Forces 13 101 13 [1,3,0,9,5,0,10,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step289143 : Forces 13 101 13 [1,3,12,9,5,0,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445910 : Forces 13 101 17 [1,3,0,9,5,12,10,11,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445911 : Forces 13 101 17 [1,3,16,9,5,12,10,11,0,7,6,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step445912 : Forces 13 101 17 [1,3,0,9,5,12,10,11,16,7,6,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step436394 : Forces 13 101 16 [1,3,0,9,5,12,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step445910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414032 : Forces 13 101 15 [1,3,0,9,5,12,10,11,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436394
  decide +kernel

theorem step368822 : Forces 13 101 14 [1,3,0,9,5,12,10,11,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step414032
  decide +kernel

theorem step289144 : Forces 13 101 13 [1,3,0,9,5,12,10,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368822
  decide +kernel

theorem step445913 : Forces 13 101 17 [1,3,0,9,5,0,10,11,12,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445914 : Forces 13 101 17 [1,3,16,9,5,0,10,11,12,7,6,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step445915 : Forces 13 101 17 [1,3,0,9,5,16,10,11,12,7,6,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step436395 : Forces 13 101 16 [1,3,0,9,5,0,10,11,12,7,6,2] [] Required := by
  refine splitGap ?_ step445913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445914⟩, True.intro⟩, True.intro⟩, step445915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414033 : Forces 13 101 15 [1,3,0,9,5,0,10,11,12,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436395
  decide +kernel

theorem step368823 : Forces 13 101 14 [1,3,0,9,5,0,10,11,12,7,6,2] [] Required := by
  refine advance 3 5 ?_ step414033
  decide +kernel

theorem step289145 : Forces 13 101 13 [1,3,0,9,5,0,10,11,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368823
  decide +kernel

theorem step199323 : Forces 13 101 12 [1,3,0,9,5,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step289142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289143⟩, True.intro⟩, True.intro⟩, step289144⟩, True.intro⟩, True.intro⟩, step289145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289146 : Forces 13 101 13 [1,3,0,9,5,0,10,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step289147 : Forces 13 101 13 [1,3,12,9,5,0,10,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step289148 : Forces 13 101 13 [1,3,0,9,5,12,10,0,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step445916 : Forces 13 101 17 [1,3,0,9,5,0,10,12,11,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445917 : Forces 13 101 17 [1,3,16,9,5,0,10,12,11,7,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step445918 : Forces 13 101 17 [1,3,0,9,5,16,10,12,11,7,6,2] [] Required := by
  refine collision 5 7 8 12 26 ?_
  decide +kernel

theorem step436396 : Forces 13 101 16 [1,3,0,9,5,0,10,12,11,7,6,2] [] Required := by
  refine splitGap ?_ step445916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445917⟩, True.intro⟩, True.intro⟩, step445918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414034 : Forces 13 101 15 [1,3,0,9,5,0,10,12,11,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436396
  decide +kernel

theorem step368824 : Forces 13 101 14 [1,3,0,9,5,0,10,12,11,7,6,2] [] Required := by
  refine advance 3 5 ?_ step414034
  decide +kernel

theorem step289149 : Forces 13 101 13 [1,3,0,9,5,0,10,12,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368824
  decide +kernel

theorem step199324 : Forces 13 101 12 [1,3,0,9,5,0,10,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step289146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289147⟩, True.intro⟩, True.intro⟩, step289148⟩, True.intro⟩, step289149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125235 : Forces 13 101 11 [1,3,0,9,5,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step199320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199321⟩, True.intro⟩, True.intro⟩, step199322⟩, True.intro⟩, step199323⟩, step199324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199325 : Forces 13 101 12 [1,3,0,9,5,0,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step199326 : Forces 13 101 12 [1,3,11,9,5,0,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step199327 : Forces 13 101 12 [1,3,0,9,5,11,0,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step289150 : Forces 13 101 13 [1,3,0,9,5,0,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step289151 : Forces 13 101 13 [1,3,12,9,5,0,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445919 : Forces 13 101 17 [1,3,0,9,5,12,11,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445920 : Forces 13 101 17 [1,3,16,9,5,12,11,10,0,7,6,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step445921 : Forces 13 101 17 [1,3,0,9,5,12,11,10,16,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step436397 : Forces 13 101 16 [1,3,0,9,5,12,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step445919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414035 : Forces 13 101 15 [1,3,0,9,5,12,11,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436397
  decide +kernel

theorem step368825 : Forces 13 101 14 [1,3,0,9,5,12,11,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step414035
  decide +kernel

theorem step289152 : Forces 13 101 13 [1,3,0,9,5,12,11,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368825
  decide +kernel

theorem step445922 : Forces 13 101 17 [1,3,0,9,5,0,11,10,12,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445923 : Forces 13 101 17 [1,3,16,9,5,0,11,10,12,7,6,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step445924 : Forces 13 101 17 [1,3,0,9,5,16,11,10,12,7,6,2] [] Required := by
  refine collision 5 7 8 12 27 ?_
  decide +kernel

theorem step436398 : Forces 13 101 16 [1,3,0,9,5,0,11,10,12,7,6,2] [] Required := by
  refine splitGap ?_ step445922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445923⟩, True.intro⟩, True.intro⟩, step445924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414036 : Forces 13 101 15 [1,3,0,9,5,0,11,10,12,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436398
  decide +kernel

theorem step368826 : Forces 13 101 14 [1,3,0,9,5,0,11,10,12,7,6,2] [] Required := by
  refine advance 3 5 ?_ step414036
  decide +kernel

theorem step289153 : Forces 13 101 13 [1,3,0,9,5,0,11,10,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368826
  decide +kernel

theorem step199328 : Forces 13 101 12 [1,3,0,9,5,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step289150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289151⟩, True.intro⟩, True.intro⟩, step289152⟩, True.intro⟩, True.intro⟩, step289153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289154 : Forces 13 101 13 [1,3,0,9,5,0,0,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step289155 : Forces 13 101 13 [1,3,12,9,5,0,0,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step289156 : Forces 13 101 13 [1,3,0,9,5,12,0,10,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step445925 : Forces 13 101 17 [1,3,0,9,5,0,12,10,11,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445926 : Forces 13 101 17 [1,3,16,9,5,0,12,10,11,7,6,2] [] Required := by
  refine collision 0 5 7 11 34 ?_
  decide +kernel

theorem step445927 : Forces 13 101 17 [1,3,0,9,5,16,12,10,11,7,6,2] [] Required := by
  refine collision 5 7 7 10 28 ?_
  decide +kernel

theorem step436399 : Forces 13 101 16 [1,3,0,9,5,0,12,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step445925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445926⟩, True.intro⟩, True.intro⟩, step445927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414037 : Forces 13 101 15 [1,3,0,9,5,0,12,10,11,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436399
  decide +kernel

theorem step368827 : Forces 13 101 14 [1,3,0,9,5,0,12,10,11,7,6,2] [] Required := by
  refine advance 3 5 ?_ step414037
  decide +kernel

theorem step289157 : Forces 13 101 13 [1,3,0,9,5,0,12,10,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368827
  decide +kernel

theorem step199329 : Forces 13 101 12 [1,3,0,9,5,0,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step289154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289155⟩, True.intro⟩, True.intro⟩, step289156⟩, step289157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125236 : Forces 13 101 11 [1,3,0,9,5,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step199325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199326⟩, True.intro⟩, True.intro⟩, step199327⟩, step199328⟩, True.intro⟩, step199329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199330 : Forces 13 101 12 [1,3,0,9,5,0,0,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step199331 : Forces 13 101 12 [1,3,11,9,5,0,0,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step199332 : Forces 13 101 12 [1,3,0,9,5,11,0,0,10,7,6,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step289158 : Forces 13 101 13 [1,3,0,9,5,0,11,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step289159 : Forces 13 101 13 [1,3,12,9,5,0,11,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step289160 : Forces 13 101 13 [1,3,0,9,5,12,11,0,10,7,6,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step289161 : Forces 13 101 13 [1,3,0,9,5,0,11,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step199333 : Forces 13 101 12 [1,3,0,9,5,0,11,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step289158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289159⟩, True.intro⟩, True.intro⟩, step289160⟩, True.intro⟩, step289161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199334 : Forces 13 101 12 [1,3,0,9,5,0,0,11,10,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step125237 : Forces 13 101 11 [1,3,0,9,5,0,0,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step199330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199331⟩, True.intro⟩, True.intro⟩, step199332⟩, step199333⟩, step199334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68552 : Forces 13 101 10 [1,3,0,9,5,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step125232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125233⟩, True.intro⟩, True.intro⟩, step125234⟩, step125235⟩, step125236⟩, step125237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125238 : Forces 13 101 11 [1,3,0,0,5,9,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step125239 : Forces 13 101 11 [1,3,10,0,5,9,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step125240 : Forces 13 101 11 [1,3,0,10,5,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step199335 : Forces 13 101 12 [1,3,0,0,5,9,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step199336 : Forces 13 101 12 [1,3,11,0,5,9,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step199337 : Forces 13 101 12 [1,3,0,11,5,9,10,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2642101c318818c2),(6667,p 0x264210)] ?_
  decide +kernel

theorem step289162 : Forces 13 101 13 [1,3,0,0,5,9,10,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step289163 : Forces 13 101 13 [1,3,12,0,5,9,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445928 : Forces 13 101 17 [1,3,0,12,5,9,10,11,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445929 : Forces 13 101 17 [1,3,16,12,5,9,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step450603 : Forces 13 101 19 [1,3,0,12,5,9,10,11,16,7,6,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450604 : Forces 13 101 19 [1,3,18,12,5,9,10,11,16,7,6,2] [] Required := by
  refine collision 0 4 7 10 34 ?_
  decide +kernel

theorem step449633 : Forces 13 101 18 [1,3,0,12,5,9,10,11,16,7,6,2] [] Required := by
  refine splitGap ?_ step450603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445930 : Forces 13 101 17 [1,3,0,12,5,9,10,11,16,7,6,2] [] Required := by
  refine advance 3 5 ?_ step449633
  decide +kernel

theorem step436400 : Forces 13 101 16 [1,3,0,12,5,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step445928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414038 : Forces 13 101 15 [1,3,0,12,5,9,10,11,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436400
  decide +kernel

theorem step368828 : Forces 13 101 14 [1,3,0,12,5,9,10,11,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step414038
  decide +kernel

theorem step289164 : Forces 13 101 13 [1,3,0,12,5,9,10,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368828
  decide +kernel

theorem step289165 : Forces 13 101 13 [1,3,0,0,5,9,10,11,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step199338 : Forces 13 101 12 [1,3,0,0,5,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step289162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289163⟩, step289164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199339 : Forces 13 101 12 [1,3,0,0,5,9,10,0,11,7,6,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step125241 : Forces 13 101 11 [1,3,0,0,5,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step199335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199336⟩, step199337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199338⟩, step199339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199340 : Forces 13 101 12 [1,3,0,0,5,9,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step199341 : Forces 13 101 12 [1,3,11,0,5,9,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step199342 : Forces 13 101 12 [1,3,0,11,5,9,0,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step289166 : Forces 13 101 13 [1,3,0,0,5,9,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step289167 : Forces 13 101 13 [1,3,12,0,5,9,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445931 : Forces 13 101 17 [1,3,0,12,5,9,11,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445932 : Forces 13 101 17 [1,3,16,12,5,9,11,10,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step445933 : Forces 13 101 17 [1,3,0,12,5,9,11,10,16,7,6,2] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step436401 : Forces 13 101 16 [1,3,0,12,5,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step445931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414039 : Forces 13 101 15 [1,3,0,12,5,9,11,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436401
  decide +kernel

theorem step368829 : Forces 13 101 14 [1,3,0,12,5,9,11,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step414039
  decide +kernel

theorem step289168 : Forces 13 101 13 [1,3,0,12,5,9,11,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368829
  decide +kernel

theorem step289169 : Forces 13 101 13 [1,3,0,0,5,9,11,10,12,7,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step199343 : Forces 13 101 12 [1,3,0,0,5,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step289166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289167⟩, step289168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289170 : Forces 13 101 13 [1,3,0,0,5,9,0,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step289171 : Forces 13 101 13 [1,3,12,0,5,9,0,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step289172 : Forces 13 101 13 [1,3,0,12,5,9,0,10,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step289173 : Forces 13 101 13 [1,3,0,0,5,9,12,10,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step199344 : Forces 13 101 12 [1,3,0,0,5,9,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step289170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289171⟩, step289172⟩, True.intro⟩, True.intro⟩, step289173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125242 : Forces 13 101 11 [1,3,0,0,5,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step199340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199341⟩, step199342⟩, True.intro⟩, True.intro⟩, step199343⟩, True.intro⟩, step199344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125243 : Forces 13 101 11 [1,3,0,0,5,9,0,0,10,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x2688e730b1c318818c2),(1,p 0x111ce71618c6)] ?_
  decide +kernel

theorem step68553 : Forces 13 101 10 [1,3,0,0,5,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step125238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125239⟩, step125240⟩, True.intro⟩, True.intro⟩, step125241⟩, step125242⟩, step125243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125244 : Forces 13 101 11 [1,3,0,0,5,0,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step125245 : Forces 13 101 11 [1,3,10,0,5,0,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step125246 : Forces 13 101 11 [1,3,0,10,5,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step125247 : Forces 13 101 11 [1,3,0,0,5,10,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step199345 : Forces 13 101 12 [1,3,0,0,5,0,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step199346 : Forces 13 101 12 [1,3,11,0,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step289174 : Forces 13 101 13 [1,3,0,11,5,0,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step289175 : Forces 13 101 13 [1,3,12,11,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414040 : Forces 13 101 15 [1,3,0,11,5,12,9,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414041 : Forces 13 101 15 [1,3,14,11,5,12,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step414042 : Forces 13 101 15 [1,3,0,11,5,12,9,10,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step368830 : Forces 13 101 14 [1,3,0,11,5,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step414040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289176 : Forces 13 101 13 [1,3,0,11,5,12,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368830
  decide +kernel

theorem step289177 : Forces 13 101 13 [1,3,0,11,5,0,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step199347 : Forces 13 101 12 [1,3,0,11,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step289174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289175⟩, True.intro⟩, True.intro⟩, step289176⟩, True.intro⟩, True.intro⟩, step289177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289178 : Forces 13 101 13 [1,3,0,0,5,11,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step289179 : Forces 13 101 13 [1,3,12,0,5,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414043 : Forces 13 101 15 [1,3,0,12,5,11,9,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414044 : Forces 13 101 15 [1,3,14,12,5,11,9,10,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step414045 : Forces 13 101 15 [1,3,0,12,5,11,9,10,14,7,6,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step368831 : Forces 13 101 14 [1,3,0,12,5,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step414043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289180 : Forces 13 101 13 [1,3,0,12,5,11,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368831
  decide +kernel

theorem step289181 : Forces 13 101 13 [1,3,0,0,5,11,9,10,12,7,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step199348 : Forces 13 101 12 [1,3,0,0,5,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step289178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289179⟩, step289180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289182 : Forces 13 101 13 [1,3,0,0,5,0,9,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step289183 : Forces 13 101 13 [1,3,12,0,5,0,9,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414046 : Forces 13 101 15 [1,3,0,12,5,0,9,10,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414047 : Forces 13 101 15 [1,3,14,12,5,0,9,10,11,7,6,2] [] Required := by
  refine collision 2 4 8 12 26 ?_
  decide +kernel

theorem step414048 : Forces 13 101 15 [1,3,0,12,5,14,9,10,11,7,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step368832 : Forces 13 101 14 [1,3,0,12,5,0,9,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step414046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414047⟩, True.intro⟩, True.intro⟩, step414048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289184 : Forces 13 101 13 [1,3,0,12,5,0,9,10,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368832
  decide +kernel

theorem step289185 : Forces 13 101 13 [1,3,0,0,5,12,9,10,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step199349 : Forces 13 101 12 [1,3,0,0,5,0,9,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step289182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289183⟩, step289184⟩, True.intro⟩, step289185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125248 : Forces 13 101 11 [1,3,0,0,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step199345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199346⟩, step199347⟩, True.intro⟩, step199348⟩, True.intro⟩, True.intro⟩, step199349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199350 : Forces 13 101 12 [1,3,0,0,5,0,9,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step199351 : Forces 13 101 12 [1,3,11,0,5,0,9,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step289186 : Forces 13 101 13 [1,3,0,11,5,0,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step289187 : Forces 13 101 13 [1,3,12,11,5,0,9,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step289188 : Forces 13 101 13 [1,3,0,11,5,12,9,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step414049 : Forces 13 101 15 [1,3,0,11,5,0,9,12,10,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414050 : Forces 13 101 15 [1,3,14,11,5,0,9,12,10,7,6,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step414051 : Forces 13 101 15 [1,3,0,11,5,14,9,12,10,7,6,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step368833 : Forces 13 101 14 [1,3,0,11,5,0,9,12,10,7,6,2] [] Required := by
  refine splitGap ?_ step414049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414050⟩, True.intro⟩, True.intro⟩, step414051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289189 : Forces 13 101 13 [1,3,0,11,5,0,9,12,10,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368833
  decide +kernel

theorem step199352 : Forces 13 101 12 [1,3,0,11,5,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step289186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289187⟩, True.intro⟩, True.intro⟩, step289188⟩, True.intro⟩, step289189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199353 : Forces 13 101 12 [1,3,0,0,5,11,9,0,10,7,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step289190 : Forces 13 101 13 [1,3,0,0,5,0,9,11,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step289191 : Forces 13 101 13 [1,3,12,0,5,0,9,11,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step289192 : Forces 13 101 13 [1,3,0,12,5,0,9,11,10,7,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step289193 : Forces 13 101 13 [1,3,0,0,5,12,9,11,10,7,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step199354 : Forces 13 101 12 [1,3,0,0,5,0,9,11,10,7,6,2] [] Required := by
  refine splitGap ?_ step289190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289191⟩, step289192⟩, True.intro⟩, step289193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125249 : Forces 13 101 11 [1,3,0,0,5,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step199350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199351⟩, step199352⟩, True.intro⟩, step199353⟩, True.intro⟩, step199354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68554 : Forces 13 101 10 [1,3,0,0,5,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step125244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125245⟩, step125246⟩, True.intro⟩, step125247⟩, True.intro⟩, step125248⟩, step125249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125250 : Forces 13 101 11 [1,3,0,0,5,0,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step125251 : Forces 13 101 11 [1,3,10,0,5,0,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step125252 : Forces 13 101 11 [1,3,0,10,5,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step125253 : Forces 13 101 11 [1,3,0,0,5,10,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step199355 : Forces 13 101 12 [1,3,0,0,5,0,10,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step199356 : Forces 13 101 12 [1,3,11,0,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step289194 : Forces 13 101 13 [1,3,0,11,5,0,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step289195 : Forces 13 101 13 [1,3,12,11,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414052 : Forces 13 101 15 [1,3,0,11,5,12,10,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414053 : Forces 13 101 15 [1,3,14,11,5,12,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step414054 : Forces 13 101 15 [1,3,0,11,5,12,10,9,14,7,6,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step368834 : Forces 13 101 14 [1,3,0,11,5,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step414052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289196 : Forces 13 101 13 [1,3,0,11,5,12,10,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368834
  decide +kernel

theorem step289197 : Forces 13 101 13 [1,3,0,11,5,0,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step199357 : Forces 13 101 12 [1,3,0,11,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step289194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289195⟩, True.intro⟩, True.intro⟩, step289196⟩, True.intro⟩, True.intro⟩, step289197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289198 : Forces 13 101 13 [1,3,0,0,5,11,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step289199 : Forces 13 101 13 [1,3,12,0,5,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414055 : Forces 13 101 15 [1,3,0,12,5,11,10,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414056 : Forces 13 101 15 [1,3,14,12,5,11,10,9,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step414057 : Forces 13 101 15 [1,3,0,12,5,11,10,9,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step368835 : Forces 13 101 14 [1,3,0,12,5,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step414055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289200 : Forces 13 101 13 [1,3,0,12,5,11,10,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368835
  decide +kernel

theorem step289201 : Forces 13 101 13 [1,3,0,0,5,11,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step199358 : Forces 13 101 12 [1,3,0,0,5,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step289198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289199⟩, step289200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289202 : Forces 13 101 13 [1,3,0,0,5,0,10,9,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step289203 : Forces 13 101 13 [1,3,12,0,5,0,10,9,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step414058 : Forces 13 101 15 [1,3,0,12,5,0,10,9,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414059 : Forces 13 101 15 [1,3,14,12,5,0,10,9,11,7,6,2] [] Required := by
  refine collision 2 4 8 12 26 ?_
  decide +kernel

theorem step414060 : Forces 13 101 15 [1,3,0,12,5,14,10,9,11,7,6,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step368836 : Forces 13 101 14 [1,3,0,12,5,0,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step414058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414059⟩, True.intro⟩, True.intro⟩, step414060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289204 : Forces 13 101 13 [1,3,0,12,5,0,10,9,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368836
  decide +kernel

theorem step289205 : Forces 13 101 13 [1,3,0,0,5,12,10,9,11,7,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step199359 : Forces 13 101 12 [1,3,0,0,5,0,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step289202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289203⟩, step289204⟩, True.intro⟩, step289205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125254 : Forces 13 101 11 [1,3,0,0,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step199355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199356⟩, step199357⟩, True.intro⟩, step199358⟩, True.intro⟩, True.intro⟩, step199359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199360 : Forces 13 101 12 [1,3,0,0,5,0,0,9,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step199361 : Forces 13 101 12 [1,3,11,0,5,0,0,9,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step289206 : Forces 13 101 13 [1,3,0,11,5,0,0,9,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step289207 : Forces 13 101 13 [1,3,12,11,5,0,0,9,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step289208 : Forces 13 101 13 [1,3,0,11,5,12,0,9,10,7,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step414061 : Forces 13 101 15 [1,3,0,11,5,0,12,9,10,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414062 : Forces 13 101 15 [1,3,14,11,5,0,12,9,10,7,6,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step414063 : Forces 13 101 15 [1,3,0,11,5,14,12,9,10,7,6,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step368837 : Forces 13 101 14 [1,3,0,11,5,0,12,9,10,7,6,2] [] Required := by
  refine splitGap ?_ step414061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414062⟩, True.intro⟩, True.intro⟩, step414063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289209 : Forces 13 101 13 [1,3,0,11,5,0,12,9,10,7,6,2] [] Required := by
  refine advance 9 11 ?_ step368837
  decide +kernel

theorem step199362 : Forces 13 101 12 [1,3,0,11,5,0,0,9,10,7,6,2] [] Required := by
  refine splitGap ?_ step289206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289207⟩, True.intro⟩, True.intro⟩, step289208⟩, step289209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199363 : Forces 13 101 12 [1,3,0,0,5,11,0,9,10,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x88e730b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step289210 : Forces 13 101 13 [1,3,0,0,5,0,11,9,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step289211 : Forces 13 101 13 [1,3,12,0,5,0,11,9,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step289212 : Forces 13 101 13 [1,3,0,12,5,0,11,9,10,7,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step289213 : Forces 13 101 13 [1,3,0,0,5,12,11,9,10,7,6,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step199364 : Forces 13 101 12 [1,3,0,0,5,0,11,9,10,7,6,2] [] Required := by
  refine splitGap ?_ step289210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289211⟩, step289212⟩, True.intro⟩, step289213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125255 : Forces 13 101 11 [1,3,0,0,5,0,0,9,10,7,6,2] [] Required := by
  refine splitGap ?_ step199360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199361⟩, step199362⟩, True.intro⟩, step199363⟩, step199364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68555 : Forces 13 101 10 [1,3,0,0,5,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step125250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125251⟩, step125252⟩, True.intro⟩, step125253⟩, step125254⟩, True.intro⟩, step125255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125256 : Forces 13 101 11 [1,3,0,0,5,0,0,0,9,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step125257 : Forces 13 101 11 [1,3,10,0,5,0,0,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step125258 : Forces 13 101 11 [1,3,0,10,5,0,0,0,9,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step125259 : Forces 13 101 11 [1,3,0,0,5,10,0,0,9,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step199365 : Forces 13 101 12 [1,3,0,0,5,0,10,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step199366 : Forces 13 101 12 [1,3,11,0,5,0,10,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step199367 : Forces 13 101 12 [1,3,0,11,5,0,10,0,9,7,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step199368 : Forces 13 101 12 [1,3,0,0,5,11,10,0,9,7,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step199369 : Forces 13 101 12 [1,3,0,0,5,0,10,11,9,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step125260 : Forces 13 101 11 [1,3,0,0,5,0,10,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step199365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199366⟩, step199367⟩, True.intro⟩, step199368⟩, True.intro⟩, step199369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125261 : Forces 13 101 11 [1,3,0,0,5,0,0,10,9,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step68556 : Forces 13 101 10 [1,3,0,0,5,0,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step125256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125257⟩, step125258⟩, True.intro⟩, step125259⟩, step125260⟩, step125261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32182 : Forces 13 101 9 [1,3,0,0,5,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step68550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68551⟩, step68552⟩, True.intro⟩, step68553⟩, step68554⟩, step68555⟩, step68556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14442 : Forces 13 101 8 [1,3,0,0,5,0,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step32182
  decide +kernel

theorem step6795 : Forces 13 101 7 [1,3,0,0,0,5,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
