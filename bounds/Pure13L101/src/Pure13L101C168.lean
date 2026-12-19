import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24419 : Forces 13 101 9 [1,2,0,0,0,0,0,6,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step24420 : Forces 13 101 9 [1,2,8,0,0,0,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step54834 : Forces 13 101 10 [1,2,0,8,0,0,0,6,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step54835 : Forces 13 101 10 [1,2,9,8,0,0,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105983 : Forces 13 101 11 [1,2,0,8,9,0,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105984 : Forces 13 101 11 [1,2,10,8,9,0,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351224 : Forces 13 101 14 [1,2,0,8,9,10,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351225 : Forces 13 101 14 [1,2,13,8,9,10,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351226 : Forces 13 101 14 [1,2,0,8,9,10,13,6,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step351227 : Forces 13 101 14 [1,2,0,8,9,10,0,6,13,5,7,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step258667 : Forces 13 101 13 [1,2,0,8,9,10,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351226⟩, True.intro⟩, step351227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171144 : Forces 13 101 12 [1,2,0,8,9,10,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258667
  decide +kernel

theorem step105985 : Forces 13 101 11 [1,2,0,8,9,10,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171144
  decide +kernel

theorem step105986 : Forces 13 101 11 [1,2,0,8,9,0,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step105987 : Forces 13 101 11 [1,2,0,8,9,0,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54836 : Forces 13 101 10 [1,2,0,8,9,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step105983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105984⟩, True.intro⟩, True.intro⟩, step105985⟩, step105986⟩, True.intro⟩, step105987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105988 : Forces 13 101 11 [1,2,0,8,0,9,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105989 : Forces 13 101 11 [1,2,10,8,0,9,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351228 : Forces 13 101 14 [1,2,0,8,10,9,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351229 : Forces 13 101 14 [1,2,13,8,10,9,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351230 : Forces 13 101 14 [1,2,0,8,10,9,13,6,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step351231 : Forces 13 101 14 [1,2,0,8,10,9,0,6,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step258668 : Forces 13 101 13 [1,2,0,8,10,9,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351230⟩, True.intro⟩, step351231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171145 : Forces 13 101 12 [1,2,0,8,10,9,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258668
  decide +kernel

theorem step105990 : Forces 13 101 11 [1,2,0,8,10,9,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171145
  decide +kernel

theorem step105991 : Forces 13 101 11 [1,2,0,8,0,9,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step105992 : Forces 13 101 11 [1,2,0,8,0,9,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54837 : Forces 13 101 10 [1,2,0,8,0,9,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step105988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105989⟩, True.intro⟩, step105990⟩, True.intro⟩, step105991⟩, True.intro⟩, step105992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105993 : Forces 13 101 11 [1,2,0,8,0,0,9,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105994 : Forces 13 101 11 [1,2,10,8,0,0,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351232 : Forces 13 101 14 [1,2,0,8,10,0,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351233 : Forces 13 101 14 [1,2,13,8,10,0,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404941 : Forces 13 101 15 [1,2,0,8,10,13,9,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404942 : Forces 13 101 15 [1,2,14,8,10,13,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404943 : Forces 13 101 15 [1,2,0,8,10,13,9,6,14,5,7,4] [] Required := by
  refine collision 4 7 7 11 32 ?_
  decide +kernel

theorem step351234 : Forces 13 101 14 [1,2,0,8,10,13,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step404941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351235 : Forces 13 101 14 [1,2,0,8,10,0,9,6,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step258669 : Forces 13 101 13 [1,2,0,8,10,0,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351233⟩, True.intro⟩, True.intro⟩, step351234⟩, True.intro⟩, True.intro⟩, step351235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171146 : Forces 13 101 12 [1,2,0,8,10,0,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258669
  decide +kernel

theorem step105995 : Forces 13 101 11 [1,2,0,8,10,0,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171146
  decide +kernel

theorem step351236 : Forces 13 101 14 [1,2,0,8,0,10,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351237 : Forces 13 101 14 [1,2,13,8,0,10,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404944 : Forces 13 101 15 [1,2,0,8,13,10,9,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404945 : Forces 13 101 15 [1,2,14,8,13,10,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404946 : Forces 13 101 15 [1,2,0,8,13,10,9,6,14,5,7,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step351238 : Forces 13 101 14 [1,2,0,8,13,10,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step404944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351239 : Forces 13 101 14 [1,2,0,8,0,10,9,6,13,5,7,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step258670 : Forces 13 101 13 [1,2,0,8,0,10,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351237⟩, True.intro⟩, step351238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171147 : Forces 13 101 12 [1,2,0,8,0,10,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258670
  decide +kernel

theorem step105996 : Forces 13 101 11 [1,2,0,8,0,10,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171147
  decide +kernel

theorem step105997 : Forces 13 101 11 [1,2,0,8,0,0,9,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54838 : Forces 13 101 10 [1,2,0,8,0,0,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step105993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105994⟩, True.intro⟩, step105995⟩, step105996⟩, True.intro⟩, True.intro⟩, step105997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54839 : Forces 13 101 10 [1,2,0,8,0,0,0,6,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24421 : Forces 13 101 9 [1,2,0,8,0,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step54834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54835⟩, True.intro⟩, step54836⟩, step54837⟩, step54838⟩, True.intro⟩, step54839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54840 : Forces 13 101 10 [1,2,0,0,8,0,0,6,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step54841 : Forces 13 101 10 [1,2,9,0,8,0,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105998 : Forces 13 101 11 [1,2,0,9,8,0,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105999 : Forces 13 101 11 [1,2,10,9,8,0,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351240 : Forces 13 101 14 [1,2,0,9,8,10,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351241 : Forces 13 101 14 [1,2,13,9,8,10,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404947 : Forces 13 101 15 [1,2,0,9,8,10,13,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404948 : Forces 13 101 15 [1,2,14,9,8,10,13,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404949 : Forces 13 101 15 [1,2,0,9,8,10,13,6,14,5,7,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step351242 : Forces 13 101 14 [1,2,0,9,8,10,13,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step404947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351243 : Forces 13 101 14 [1,2,0,9,8,10,0,6,13,5,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step258671 : Forces 13 101 13 [1,2,0,9,8,10,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351242⟩, True.intro⟩, step351243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171148 : Forces 13 101 12 [1,2,0,9,8,10,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258671
  decide +kernel

theorem step106000 : Forces 13 101 11 [1,2,0,9,8,10,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171148
  decide +kernel

theorem step106001 : Forces 13 101 11 [1,2,0,9,8,0,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step106002 : Forces 13 101 11 [1,2,0,9,8,0,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54842 : Forces 13 101 10 [1,2,0,9,8,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step105998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105999⟩, True.intro⟩, True.intro⟩, step106000⟩, step106001⟩, True.intro⟩, step106002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106003 : Forces 13 101 11 [1,2,0,0,8,9,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step106004 : Forces 13 101 11 [1,2,10,0,8,9,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351244 : Forces 13 101 14 [1,2,0,10,8,9,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351245 : Forces 13 101 14 [1,2,13,10,8,9,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404950 : Forces 13 101 15 [1,2,0,10,8,9,13,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404951 : Forces 13 101 15 [1,2,14,10,8,9,13,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404952 : Forces 13 101 15 [1,2,0,10,8,9,13,6,14,5,7,4] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step351246 : Forces 13 101 14 [1,2,0,10,8,9,13,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step404950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351247 : Forces 13 101 14 [1,2,0,10,8,9,0,6,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step258672 : Forces 13 101 13 [1,2,0,10,8,9,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351246⟩, True.intro⟩, step351247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171149 : Forces 13 101 12 [1,2,0,10,8,9,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258672
  decide +kernel

theorem step106005 : Forces 13 101 11 [1,2,0,10,8,9,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171149
  decide +kernel

theorem step106006 : Forces 13 101 11 [1,2,0,0,8,9,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step106007 : Forces 13 101 11 [1,2,0,0,8,9,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54843 : Forces 13 101 10 [1,2,0,0,8,9,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step106003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106004⟩, step106005⟩, True.intro⟩, True.intro⟩, step106006⟩, True.intro⟩, step106007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106008 : Forces 13 101 11 [1,2,0,0,8,0,9,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step106009 : Forces 13 101 11 [1,2,10,0,8,0,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351248 : Forces 13 101 14 [1,2,0,10,8,0,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351249 : Forces 13 101 14 [1,2,13,10,8,0,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404953 : Forces 13 101 15 [1,2,0,10,8,13,9,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404954 : Forces 13 101 15 [1,2,14,10,8,13,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404955 : Forces 13 101 15 [1,2,0,10,8,13,9,6,14,5,7,4] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step351250 : Forces 13 101 14 [1,2,0,10,8,13,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step404953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351251 : Forces 13 101 14 [1,2,0,10,8,0,9,6,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step258673 : Forces 13 101 13 [1,2,0,10,8,0,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351249⟩, True.intro⟩, True.intro⟩, step351250⟩, True.intro⟩, True.intro⟩, step351251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171150 : Forces 13 101 12 [1,2,0,10,8,0,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258673
  decide +kernel

theorem step106010 : Forces 13 101 11 [1,2,0,10,8,0,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171150
  decide +kernel

theorem step351252 : Forces 13 101 14 [1,2,0,0,8,10,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351253 : Forces 13 101 14 [1,2,13,0,8,10,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404956 : Forces 13 101 15 [1,2,0,13,8,10,9,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404957 : Forces 13 101 15 [1,2,14,13,8,10,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404958 : Forces 13 101 15 [1,2,0,13,8,10,9,6,14,5,7,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step351254 : Forces 13 101 14 [1,2,0,13,8,10,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step404956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351255 : Forces 13 101 14 [1,2,0,0,8,10,9,6,13,5,7,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step258674 : Forces 13 101 13 [1,2,0,0,8,10,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351253⟩, step351254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171151 : Forces 13 101 12 [1,2,0,0,8,10,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258674
  decide +kernel

theorem step106011 : Forces 13 101 11 [1,2,0,0,8,10,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171151
  decide +kernel

theorem step106012 : Forces 13 101 11 [1,2,0,0,8,0,9,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54844 : Forces 13 101 10 [1,2,0,0,8,0,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step106008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106009⟩, step106010⟩, True.intro⟩, step106011⟩, True.intro⟩, True.intro⟩, step106012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54845 : Forces 13 101 10 [1,2,0,0,8,0,0,6,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24422 : Forces 13 101 9 [1,2,0,0,8,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step54840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54841⟩, step54842⟩, True.intro⟩, step54843⟩, step54844⟩, True.intro⟩, step54845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54846 : Forces 13 101 10 [1,2,0,0,0,8,0,6,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54847 : Forces 13 101 10 [1,2,9,0,0,8,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step106013 : Forces 13 101 11 [1,2,0,9,0,8,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106014 : Forces 13 101 11 [1,2,10,9,0,8,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351256 : Forces 13 101 14 [1,2,0,9,10,8,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351257 : Forces 13 101 14 [1,2,13,9,10,8,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351258 : Forces 13 101 14 [1,2,0,9,10,8,13,6,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step351259 : Forces 13 101 14 [1,2,0,9,10,8,0,6,13,5,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step258675 : Forces 13 101 13 [1,2,0,9,10,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351258⟩, True.intro⟩, step351259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171152 : Forces 13 101 12 [1,2,0,9,10,8,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258675
  decide +kernel

theorem step106015 : Forces 13 101 11 [1,2,0,9,10,8,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171152
  decide +kernel

theorem step106016 : Forces 13 101 11 [1,2,0,9,0,8,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step106017 : Forces 13 101 11 [1,2,0,9,0,8,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54848 : Forces 13 101 10 [1,2,0,9,0,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step106013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106014⟩, True.intro⟩, step106015⟩, True.intro⟩, step106016⟩, True.intro⟩, step106017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106018 : Forces 13 101 11 [1,2,0,0,9,8,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step106019 : Forces 13 101 11 [1,2,10,0,9,8,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351260 : Forces 13 101 14 [1,2,0,10,9,8,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351261 : Forces 13 101 14 [1,2,13,10,9,8,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351262 : Forces 13 101 14 [1,2,0,10,9,8,13,6,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step351263 : Forces 13 101 14 [1,2,0,10,9,8,0,6,13,5,7,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step258676 : Forces 13 101 13 [1,2,0,10,9,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351262⟩, True.intro⟩, step351263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171153 : Forces 13 101 12 [1,2,0,10,9,8,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258676
  decide +kernel

theorem step106020 : Forces 13 101 11 [1,2,0,10,9,8,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171153
  decide +kernel

theorem step106021 : Forces 13 101 11 [1,2,0,0,9,8,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step106022 : Forces 13 101 11 [1,2,0,0,9,8,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54849 : Forces 13 101 10 [1,2,0,0,9,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step106018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106019⟩, step106020⟩, True.intro⟩, True.intro⟩, step106021⟩, True.intro⟩, step106022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106023 : Forces 13 101 11 [1,2,0,0,0,8,9,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step106024 : Forces 13 101 11 [1,2,10,0,0,8,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351264 : Forces 13 101 14 [1,2,0,10,0,8,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351265 : Forces 13 101 14 [1,2,13,10,0,8,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351266 : Forces 13 101 14 [1,2,0,10,13,8,9,6,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step351267 : Forces 13 101 14 [1,2,0,10,0,8,9,6,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step258677 : Forces 13 101 13 [1,2,0,10,0,8,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351265⟩, True.intro⟩, step351266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171154 : Forces 13 101 12 [1,2,0,10,0,8,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258677
  decide +kernel

theorem step106025 : Forces 13 101 11 [1,2,0,10,0,8,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171154
  decide +kernel

theorem step106026 : Forces 13 101 11 [1,2,0,0,10,8,9,6,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step106027 : Forces 13 101 11 [1,2,0,0,0,8,9,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54850 : Forces 13 101 10 [1,2,0,0,0,8,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step106023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106024⟩, step106025⟩, step106026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54851 : Forces 13 101 10 [1,2,0,0,0,8,0,6,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24423 : Forces 13 101 9 [1,2,0,0,0,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step54846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54847⟩, step54848⟩, step54849⟩, True.intro⟩, step54850⟩, True.intro⟩, step54851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54852 : Forces 13 101 10 [1,2,0,0,0,0,8,6,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step54853 : Forces 13 101 10 [1,2,9,0,0,0,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step106028 : Forces 13 101 11 [1,2,0,9,0,0,8,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step106029 : Forces 13 101 11 [1,2,10,9,0,0,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351268 : Forces 13 101 14 [1,2,0,9,10,0,8,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351269 : Forces 13 101 14 [1,2,13,9,10,0,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432640 : Forces 13 101 16 [1,2,0,9,10,13,8,6,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432641 : Forces 13 101 16 [1,2,15,9,10,13,8,6,0,5,7,4] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step432642 : Forces 13 101 16 [1,2,0,9,10,13,8,6,15,5,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step404959 : Forces 13 101 15 [1,2,0,9,10,13,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step432640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351270 : Forces 13 101 14 [1,2,0,9,10,13,8,6,0,5,7,4] [] Required := by
  refine advance 6 8 ?_ step404959
  decide +kernel

theorem step351271 : Forces 13 101 14 [1,2,0,9,10,0,8,6,13,5,7,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step258678 : Forces 13 101 13 [1,2,0,9,10,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351269⟩, True.intro⟩, True.intro⟩, step351270⟩, True.intro⟩, True.intro⟩, step351271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171155 : Forces 13 101 12 [1,2,0,9,10,0,8,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258678
  decide +kernel

theorem step106030 : Forces 13 101 11 [1,2,0,9,10,0,8,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171155
  decide +kernel

theorem step351272 : Forces 13 101 14 [1,2,0,9,0,10,8,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351273 : Forces 13 101 14 [1,2,13,9,0,10,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432643 : Forces 13 101 16 [1,2,0,9,13,10,8,6,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432644 : Forces 13 101 16 [1,2,15,9,13,10,8,6,0,5,7,4] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step432645 : Forces 13 101 16 [1,2,0,9,13,10,8,6,15,5,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step404960 : Forces 13 101 15 [1,2,0,9,13,10,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step432643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351274 : Forces 13 101 14 [1,2,0,9,13,10,8,6,0,5,7,4] [] Required := by
  refine advance 6 8 ?_ step404960
  decide +kernel

theorem step351275 : Forces 13 101 14 [1,2,0,9,0,10,8,6,13,5,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step258679 : Forces 13 101 13 [1,2,0,9,0,10,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351273⟩, True.intro⟩, step351274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171156 : Forces 13 101 12 [1,2,0,9,0,10,8,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258679
  decide +kernel

theorem step106031 : Forces 13 101 11 [1,2,0,9,0,10,8,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171156
  decide +kernel

theorem step106032 : Forces 13 101 11 [1,2,0,9,0,0,8,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54854 : Forces 13 101 10 [1,2,0,9,0,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step106028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106029⟩, True.intro⟩, step106030⟩, step106031⟩, True.intro⟩, True.intro⟩, step106032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106033 : Forces 13 101 11 [1,2,0,0,9,0,8,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step106034 : Forces 13 101 11 [1,2,10,0,9,0,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351276 : Forces 13 101 14 [1,2,0,10,9,0,8,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351277 : Forces 13 101 14 [1,2,13,10,9,0,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432646 : Forces 13 101 16 [1,2,0,10,9,13,8,6,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432647 : Forces 13 101 16 [1,2,15,10,9,13,8,6,0,5,7,4] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step432648 : Forces 13 101 16 [1,2,0,10,9,13,8,6,15,5,7,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step404961 : Forces 13 101 15 [1,2,0,10,9,13,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step432646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351278 : Forces 13 101 14 [1,2,0,10,9,13,8,6,0,5,7,4] [] Required := by
  refine advance 6 8 ?_ step404961
  decide +kernel

theorem step351279 : Forces 13 101 14 [1,2,0,10,9,0,8,6,13,5,7,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step258680 : Forces 13 101 13 [1,2,0,10,9,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351277⟩, True.intro⟩, True.intro⟩, step351278⟩, True.intro⟩, True.intro⟩, step351279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171157 : Forces 13 101 12 [1,2,0,10,9,0,8,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258680
  decide +kernel

theorem step106035 : Forces 13 101 11 [1,2,0,10,9,0,8,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171157
  decide +kernel

theorem step351280 : Forces 13 101 14 [1,2,0,0,9,10,8,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351281 : Forces 13 101 14 [1,2,13,0,9,10,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432649 : Forces 13 101 16 [1,2,0,13,9,10,8,6,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432650 : Forces 13 101 16 [1,2,15,13,9,10,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step432651 : Forces 13 101 16 [1,2,0,13,9,10,8,6,15,5,7,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step404962 : Forces 13 101 15 [1,2,0,13,9,10,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step432649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351282 : Forces 13 101 14 [1,2,0,13,9,10,8,6,0,5,7,4] [] Required := by
  refine advance 6 8 ?_ step404962
  decide +kernel

theorem step351283 : Forces 13 101 14 [1,2,0,0,9,10,8,6,13,5,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step258681 : Forces 13 101 13 [1,2,0,0,9,10,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351281⟩, step351282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171158 : Forces 13 101 12 [1,2,0,0,9,10,8,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258681
  decide +kernel

theorem step106036 : Forces 13 101 11 [1,2,0,0,9,10,8,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171158
  decide +kernel

theorem step106037 : Forces 13 101 11 [1,2,0,0,9,0,8,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54855 : Forces 13 101 10 [1,2,0,0,9,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step106033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106034⟩, step106035⟩, True.intro⟩, step106036⟩, True.intro⟩, True.intro⟩, step106037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106038 : Forces 13 101 11 [1,2,0,0,0,9,8,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step106039 : Forces 13 101 11 [1,2,10,0,0,9,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351284 : Forces 13 101 14 [1,2,0,10,0,9,8,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351285 : Forces 13 101 14 [1,2,13,10,0,9,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351286 : Forces 13 101 14 [1,2,0,10,13,9,8,6,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step351287 : Forces 13 101 14 [1,2,0,10,0,9,8,6,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step258682 : Forces 13 101 13 [1,2,0,10,0,9,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step351284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351285⟩, True.intro⟩, step351286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171159 : Forces 13 101 12 [1,2,0,10,0,9,8,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258682
  decide +kernel

theorem step106040 : Forces 13 101 11 [1,2,0,10,0,9,8,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171159
  decide +kernel

theorem step106041 : Forces 13 101 11 [1,2,0,0,10,9,8,6,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step106042 : Forces 13 101 11 [1,2,0,0,0,9,8,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step54856 : Forces 13 101 10 [1,2,0,0,0,9,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step106038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106039⟩, step106040⟩, step106041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54857 : Forces 13 101 10 [1,2,0,0,0,0,8,6,9,5,7,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step24424 : Forces 13 101 9 [1,2,0,0,0,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step54852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54853⟩, step54854⟩, step54855⟩, step54856⟩, True.intro⟩, True.intro⟩, step54857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24425 : Forces 13 101 9 [1,2,0,0,0,0,0,6,8,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step11028 : Forces 13 101 8 [1,2,0,0,0,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step24419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24420⟩, step24421⟩, step24422⟩, step24423⟩, step24424⟩, True.intro⟩, step24425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4354 : Forces 13 101 7 [1,2,0,0,0,0,0,0,6,5,0,4] [] Required := by
  refine priced 6 [(1,p 0x19316a18b4954d13cd24418820c2)] ?_
  decide +kernel

theorem step11029 : Forces 13 101 8 [1,2,0,0,0,0,0,0,0,5,6,4] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step11030 : Forces 13 101 8 [1,2,7,0,0,0,0,0,0,5,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

end Pure13L101
