import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87487 : Forces 13 101 10 [1,6,0,8,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step87488 : Forces 13 101 10 [1,6,9,8,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step149379 : Forces 13 101 11 [1,6,0,8,4,9,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step149380 : Forces 13 101 11 [1,6,10,8,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step227770 : Forces 13 101 12 [1,6,0,8,4,9,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step227771 : Forces 13 101 12 [1,6,11,8,4,9,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step227772 : Forces 13 101 12 [1,6,0,8,4,9,10,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step425306 : Forces 13 101 15 [1,6,0,8,4,9,10,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step425307 : Forces 13 101 15 [1,6,14,8,4,9,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step441864 : Forces 13 101 16 [1,6,0,8,4,9,10,14,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441865 : Forces 13 101 16 [1,6,15,8,4,9,10,14,11,0,3,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step441866 : Forces 13 101 16 [1,6,0,8,4,9,10,14,11,15,3,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step425308 : Forces 13 101 15 [1,6,0,8,4,9,10,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step441864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425309 : Forces 13 101 15 [1,6,0,8,4,9,10,0,11,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step388902 : Forces 13 101 14 [1,6,0,8,4,9,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step425306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425308⟩, True.intro⟩, step425309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321166 : Forces 13 101 13 [1,6,0,8,4,9,10,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step388902
  decide +kernel

theorem step227773 : Forces 13 101 12 [1,6,0,8,4,9,10,0,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321166
  decide +kernel

theorem step227774 : Forces 13 101 12 [1,6,0,8,4,9,10,0,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c842020c6),(1,p 0x264210)] ?_
  decide +kernel

theorem step149381 : Forces 13 101 11 [1,6,0,8,4,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227772⟩, step227773⟩, step227774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227775 : Forces 13 101 12 [1,6,0,8,4,9,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step227776 : Forces 13 101 12 [1,6,11,8,4,9,0,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step227777 : Forces 13 101 12 [1,6,0,8,4,9,11,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step227778 : Forces 13 101 12 [1,6,0,8,4,9,0,10,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step227779 : Forces 13 101 12 [1,6,0,8,4,9,0,10,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x12948739c20c6),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step149382 : Forces 13 101 11 [1,6,0,8,4,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227777⟩, True.intro⟩, step227778⟩, step227779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227780 : Forces 13 101 12 [1,6,0,8,4,9,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step227781 : Forces 13 101 12 [1,6,11,8,4,9,0,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step425310 : Forces 13 101 15 [1,6,0,8,4,9,11,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step425311 : Forces 13 101 15 [1,6,14,8,4,9,11,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step425312 : Forces 13 101 15 [1,6,0,8,4,9,11,14,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step425313 : Forces 13 101 15 [1,6,0,8,4,9,11,0,10,14,3,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step388903 : Forces 13 101 14 [1,6,0,8,4,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step425310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425312⟩, True.intro⟩, step425313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321167 : Forces 13 101 13 [1,6,0,8,4,9,11,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step388903
  decide +kernel

theorem step227782 : Forces 13 101 12 [1,6,0,8,4,9,11,0,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321167
  decide +kernel

theorem step227783 : Forces 13 101 12 [1,6,0,8,4,9,0,11,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step227784 : Forces 13 101 12 [1,6,0,8,4,9,0,0,10,11,3,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step149383 : Forces 13 101 11 [1,6,0,8,4,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227782⟩, step227783⟩, True.intro⟩, step227784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149384 : Forces 13 101 11 [1,6,0,8,4,9,0,0,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87489 : Forces 13 101 10 [1,6,0,8,4,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149381⟩, step149382⟩, step149383⟩, step149384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149385 : Forces 13 101 11 [1,6,0,8,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step149386 : Forces 13 101 11 [1,6,10,8,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step227785 : Forces 13 101 12 [1,6,0,8,4,10,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step227786 : Forces 13 101 12 [1,6,11,8,4,10,9,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step388904 : Forces 13 101 14 [1,6,0,8,4,10,9,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388905 : Forces 13 101 14 [1,6,13,8,4,10,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441867 : Forces 13 101 16 [1,6,0,8,4,10,9,11,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441868 : Forces 13 101 16 [1,6,15,8,4,10,9,11,13,0,3,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step441869 : Forces 13 101 16 [1,6,0,8,4,10,9,11,13,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step425314 : Forces 13 101 15 [1,6,0,8,4,10,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step441867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388906 : Forces 13 101 14 [1,6,0,8,4,10,9,11,13,0,3,2] [] Required := by
  refine advance 4 6 ?_ step425314
  decide +kernel

theorem step441870 : Forces 13 101 16 [1,6,0,8,4,10,9,11,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441871 : Forces 13 101 16 [1,6,15,8,4,10,9,11,0,13,3,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step441872 : Forces 13 101 16 [1,6,0,8,4,10,9,11,15,13,3,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step425315 : Forces 13 101 15 [1,6,0,8,4,10,9,11,0,13,3,2] [] Required := by
  refine splitGap ?_ step441870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388907 : Forces 13 101 14 [1,6,0,8,4,10,9,11,0,13,3,2] [] Required := by
  refine advance 4 6 ?_ step425315
  decide +kernel

theorem step321168 : Forces 13 101 13 [1,6,0,8,4,10,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step388904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388906⟩, step388907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227787 : Forces 13 101 12 [1,6,0,8,4,10,9,11,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321168
  decide +kernel

theorem step388908 : Forces 13 101 14 [1,6,0,8,4,10,9,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388909 : Forces 13 101 14 [1,6,13,8,4,10,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step388910 : Forces 13 101 14 [1,6,0,8,4,10,9,13,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step441873 : Forces 13 101 16 [1,6,0,8,4,10,9,0,11,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step441874 : Forces 13 101 16 [1,6,15,8,4,10,9,0,11,13,3,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step441875 : Forces 13 101 16 [1,6,0,8,4,10,9,15,11,13,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step425316 : Forces 13 101 15 [1,6,0,8,4,10,9,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step441873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388911 : Forces 13 101 14 [1,6,0,8,4,10,9,0,11,13,3,2] [] Required := by
  refine advance 4 6 ?_ step425316
  decide +kernel

theorem step321169 : Forces 13 101 13 [1,6,0,8,4,10,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step388908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388910⟩, True.intro⟩, step388911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227788 : Forces 13 101 12 [1,6,0,8,4,10,9,0,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321169
  decide +kernel

theorem step227789 : Forces 13 101 12 [1,6,0,8,4,10,9,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149387 : Forces 13 101 11 [1,6,0,8,4,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227787⟩, step227788⟩, step227789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227790 : Forces 13 101 12 [1,6,0,8,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step227791 : Forces 13 101 12 [1,6,11,8,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step388912 : Forces 13 101 14 [1,6,0,8,4,11,9,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388913 : Forces 13 101 14 [1,6,13,8,4,11,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step388914 : Forces 13 101 14 [1,6,0,8,4,11,9,10,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step425317 : Forces 13 101 15 [1,6,0,8,4,11,9,10,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step425318 : Forces 13 101 15 [1,6,14,8,4,11,9,10,0,13,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step425319 : Forces 13 101 15 [1,6,0,8,4,11,9,10,14,13,3,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step388915 : Forces 13 101 14 [1,6,0,8,4,11,9,10,0,13,3,2] [] Required := by
  refine splitGap ?_ step425317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321170 : Forces 13 101 13 [1,6,0,8,4,11,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step388912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388914⟩, step388915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227792 : Forces 13 101 12 [1,6,0,8,4,11,9,10,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321170
  decide +kernel

theorem step388916 : Forces 13 101 14 [1,6,0,8,4,0,9,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388917 : Forces 13 101 14 [1,6,13,8,4,0,9,10,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step425320 : Forces 13 101 15 [1,6,0,8,4,13,9,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425321 : Forces 13 101 15 [1,6,14,8,4,13,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step425322 : Forces 13 101 15 [1,6,0,8,4,13,9,10,11,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step388918 : Forces 13 101 14 [1,6,0,8,4,13,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step425320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425323 : Forces 13 101 15 [1,6,0,8,4,0,9,10,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425324 : Forces 13 101 15 [1,6,14,8,4,0,9,10,11,13,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step425325 : Forces 13 101 15 [1,6,0,8,4,14,9,10,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step388919 : Forces 13 101 14 [1,6,0,8,4,0,9,10,11,13,3,2] [] Required := by
  refine splitGap ?_ step425323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425324⟩, True.intro⟩, True.intro⟩, step425325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321171 : Forces 13 101 13 [1,6,0,8,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step388916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388917⟩, True.intro⟩, True.intro⟩, step388918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227793 : Forces 13 101 12 [1,6,0,8,4,0,9,10,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321171
  decide +kernel

theorem step388920 : Forces 13 101 14 [1,6,0,8,4,0,9,10,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388921 : Forces 13 101 14 [1,6,13,8,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441876 : Forces 13 101 16 [1,6,0,8,4,13,9,10,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441877 : Forces 13 101 16 [1,6,15,8,4,13,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step441878 : Forces 13 101 16 [1,6,0,8,4,13,9,10,15,11,3,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step425326 : Forces 13 101 15 [1,6,0,8,4,13,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step441876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388922 : Forces 13 101 14 [1,6,0,8,4,13,9,10,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425326
  decide +kernel

theorem step441879 : Forces 13 101 16 [1,6,0,8,4,0,9,10,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441880 : Forces 13 101 16 [1,6,15,8,4,0,9,10,13,11,3,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step441881 : Forces 13 101 16 [1,6,0,8,4,15,9,10,13,11,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step425327 : Forces 13 101 15 [1,6,0,8,4,0,9,10,13,11,3,2] [] Required := by
  refine splitGap ?_ step441879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441880⟩, True.intro⟩, True.intro⟩, step441881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388923 : Forces 13 101 14 [1,6,0,8,4,0,9,10,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425327
  decide +kernel

theorem step321172 : Forces 13 101 13 [1,6,0,8,4,0,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step388920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388921⟩, True.intro⟩, True.intro⟩, step388922⟩, True.intro⟩, True.intro⟩, step388923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227794 : Forces 13 101 12 [1,6,0,8,4,0,9,10,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step321172
  decide +kernel

theorem step149388 : Forces 13 101 11 [1,6,0,8,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227791⟩, True.intro⟩, True.intro⟩, step227792⟩, True.intro⟩, True.intro⟩, step227793⟩, step227794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227795 : Forces 13 101 12 [1,6,0,8,4,0,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227796 : Forces 13 101 12 [1,6,11,8,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388924 : Forces 13 101 14 [1,6,0,8,4,11,9,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388925 : Forces 13 101 14 [1,6,13,8,4,11,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step388926 : Forces 13 101 14 [1,6,0,8,4,11,9,13,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step388927 : Forces 13 101 14 [1,6,0,8,4,11,9,0,10,13,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step321173 : Forces 13 101 13 [1,6,0,8,4,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step388924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388926⟩, True.intro⟩, step388927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227797 : Forces 13 101 12 [1,6,0,8,4,11,9,0,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321173
  decide +kernel

theorem step388928 : Forces 13 101 14 [1,6,0,8,4,0,9,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388929 : Forces 13 101 14 [1,6,13,8,4,0,9,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step425328 : Forces 13 101 15 [1,6,0,8,4,13,9,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425329 : Forces 13 101 15 [1,6,14,8,4,13,9,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step425330 : Forces 13 101 15 [1,6,0,8,4,13,9,11,10,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step388930 : Forces 13 101 14 [1,6,0,8,4,13,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step425328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425331 : Forces 13 101 15 [1,6,0,8,4,0,9,11,10,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425332 : Forces 13 101 15 [1,6,14,8,4,0,9,11,10,13,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step425333 : Forces 13 101 15 [1,6,0,8,4,14,9,11,10,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step388931 : Forces 13 101 14 [1,6,0,8,4,0,9,11,10,13,3,2] [] Required := by
  refine splitGap ?_ step425331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425332⟩, True.intro⟩, True.intro⟩, step425333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321174 : Forces 13 101 13 [1,6,0,8,4,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step388928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388929⟩, True.intro⟩, True.intro⟩, step388930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227798 : Forces 13 101 12 [1,6,0,8,4,0,9,11,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321174
  decide +kernel

theorem step388932 : Forces 13 101 14 [1,6,0,8,4,0,9,0,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388933 : Forces 13 101 14 [1,6,13,8,4,0,9,0,10,11,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step388934 : Forces 13 101 14 [1,6,0,8,4,13,9,0,10,11,3,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step441882 : Forces 13 101 16 [1,6,0,8,4,0,9,13,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441883 : Forces 13 101 16 [1,6,15,8,4,0,9,13,10,11,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step441884 : Forces 13 101 16 [1,6,0,8,4,15,9,13,10,11,3,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step425334 : Forces 13 101 15 [1,6,0,8,4,0,9,13,10,11,3,2] [] Required := by
  refine splitGap ?_ step441882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441883⟩, True.intro⟩, True.intro⟩, step441884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388935 : Forces 13 101 14 [1,6,0,8,4,0,9,13,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425334
  decide +kernel

theorem step321175 : Forces 13 101 13 [1,6,0,8,4,0,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step388932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388933⟩, True.intro⟩, True.intro⟩, step388934⟩, True.intro⟩, step388935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227799 : Forces 13 101 12 [1,6,0,8,4,0,9,0,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step321175
  decide +kernel

theorem step149389 : Forces 13 101 11 [1,6,0,8,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227796⟩, True.intro⟩, True.intro⟩, step227797⟩, True.intro⟩, step227798⟩, True.intro⟩, step227799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149390 : Forces 13 101 11 [1,6,0,8,4,0,9,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step87490 : Forces 13 101 10 [1,6,0,8,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149386⟩, True.intro⟩, True.intro⟩, step149387⟩, True.intro⟩, step149388⟩, step149389⟩, step149390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149391 : Forces 13 101 11 [1,6,0,8,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step149392 : Forces 13 101 11 [1,6,10,8,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32c9294134473143188)] ?_
  decide +kernel

theorem step227800 : Forces 13 101 12 [1,6,0,8,4,10,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step227801 : Forces 13 101 12 [1,6,11,8,4,10,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step388936 : Forces 13 101 14 [1,6,0,8,4,10,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388937 : Forces 13 101 14 [1,6,13,8,4,10,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step388938 : Forces 13 101 14 [1,6,0,8,4,10,11,9,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step441885 : Forces 13 101 16 [1,6,0,8,4,10,11,9,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441886 : Forces 13 101 16 [1,6,15,8,4,10,11,9,0,13,3,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step441887 : Forces 13 101 16 [1,6,0,8,4,10,11,9,15,13,3,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step425335 : Forces 13 101 15 [1,6,0,8,4,10,11,9,0,13,3,2] [] Required := by
  refine splitGap ?_ step441885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388939 : Forces 13 101 14 [1,6,0,8,4,10,11,9,0,13,3,2] [] Required := by
  refine advance 4 6 ?_ step425335
  decide +kernel

theorem step321176 : Forces 13 101 13 [1,6,0,8,4,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step388936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388938⟩, step388939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227802 : Forces 13 101 12 [1,6,0,8,4,10,11,9,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321176
  decide +kernel

theorem step388940 : Forces 13 101 14 [1,6,0,8,4,10,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388941 : Forces 13 101 14 [1,6,13,8,4,10,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step388942 : Forces 13 101 14 [1,6,0,8,4,10,13,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step441888 : Forces 13 101 16 [1,6,0,8,4,10,0,9,11,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step441889 : Forces 13 101 16 [1,6,15,8,4,10,0,9,11,13,3,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step441890 : Forces 13 101 16 [1,6,0,8,4,10,15,9,11,13,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step425336 : Forces 13 101 15 [1,6,0,8,4,10,0,9,11,13,3,2] [] Required := by
  refine splitGap ?_ step441888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388943 : Forces 13 101 14 [1,6,0,8,4,10,0,9,11,13,3,2] [] Required := by
  refine advance 4 6 ?_ step425336
  decide +kernel

theorem step321177 : Forces 13 101 13 [1,6,0,8,4,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step388940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388942⟩, True.intro⟩, True.intro⟩, step388943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227803 : Forces 13 101 12 [1,6,0,8,4,10,0,9,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321177
  decide +kernel

theorem step227804 : Forces 13 101 12 [1,6,0,8,4,10,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149393 : Forces 13 101 11 [1,6,0,8,4,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227802⟩, True.intro⟩, step227803⟩, step227804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227805 : Forces 13 101 12 [1,6,0,8,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step227806 : Forces 13 101 12 [1,6,11,8,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step388944 : Forces 13 101 14 [1,6,0,8,4,11,10,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388945 : Forces 13 101 14 [1,6,13,8,4,11,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step425337 : Forces 13 101 15 [1,6,0,8,4,11,10,9,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425338 : Forces 13 101 15 [1,6,14,8,4,11,10,9,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step425339 : Forces 13 101 15 [1,6,0,8,4,11,10,9,13,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step388946 : Forces 13 101 14 [1,6,0,8,4,11,10,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step425337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425340 : Forces 13 101 15 [1,6,0,8,4,11,10,9,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step425341 : Forces 13 101 15 [1,6,14,8,4,11,10,9,0,13,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step425342 : Forces 13 101 15 [1,6,0,8,4,11,10,9,14,13,3,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step388947 : Forces 13 101 14 [1,6,0,8,4,11,10,9,0,13,3,2] [] Required := by
  refine splitGap ?_ step425340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321178 : Forces 13 101 13 [1,6,0,8,4,11,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step388944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388946⟩, step388947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227807 : Forces 13 101 12 [1,6,0,8,4,11,10,9,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321178
  decide +kernel

theorem step388948 : Forces 13 101 14 [1,6,0,8,4,0,10,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388949 : Forces 13 101 14 [1,6,13,8,4,0,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step425343 : Forces 13 101 15 [1,6,0,8,4,13,10,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425344 : Forces 13 101 15 [1,6,14,8,4,13,10,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425345 : Forces 13 101 15 [1,6,0,8,4,13,10,9,11,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step388950 : Forces 13 101 14 [1,6,0,8,4,13,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step425343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425346 : Forces 13 101 15 [1,6,0,8,4,0,10,9,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425347 : Forces 13 101 15 [1,6,14,8,4,0,10,9,11,13,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step425348 : Forces 13 101 15 [1,6,0,8,4,14,10,9,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step388951 : Forces 13 101 14 [1,6,0,8,4,0,10,9,11,13,3,2] [] Required := by
  refine splitGap ?_ step425346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425347⟩, True.intro⟩, True.intro⟩, step425348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321179 : Forces 13 101 13 [1,6,0,8,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step388948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388949⟩, True.intro⟩, True.intro⟩, step388950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227808 : Forces 13 101 12 [1,6,0,8,4,0,10,9,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321179
  decide +kernel

theorem step388952 : Forces 13 101 14 [1,6,0,8,4,0,10,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388953 : Forces 13 101 14 [1,6,13,8,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441891 : Forces 13 101 16 [1,6,0,8,4,13,10,9,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441892 : Forces 13 101 16 [1,6,15,8,4,13,10,9,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step441893 : Forces 13 101 16 [1,6,0,8,4,13,10,9,15,11,3,2] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step425349 : Forces 13 101 15 [1,6,0,8,4,13,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step441891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388954 : Forces 13 101 14 [1,6,0,8,4,13,10,9,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425349
  decide +kernel

theorem step441894 : Forces 13 101 16 [1,6,0,8,4,0,10,9,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441895 : Forces 13 101 16 [1,6,15,8,4,0,10,9,13,11,3,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step441896 : Forces 13 101 16 [1,6,0,8,4,15,10,9,13,11,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step425350 : Forces 13 101 15 [1,6,0,8,4,0,10,9,13,11,3,2] [] Required := by
  refine splitGap ?_ step441894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441895⟩, True.intro⟩, True.intro⟩, step441896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388955 : Forces 13 101 14 [1,6,0,8,4,0,10,9,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425350
  decide +kernel

theorem step321180 : Forces 13 101 13 [1,6,0,8,4,0,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step388952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388953⟩, True.intro⟩, True.intro⟩, step388954⟩, True.intro⟩, True.intro⟩, step388955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227809 : Forces 13 101 12 [1,6,0,8,4,0,10,9,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step321180
  decide +kernel

theorem step149394 : Forces 13 101 11 [1,6,0,8,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227806⟩, True.intro⟩, True.intro⟩, step227807⟩, True.intro⟩, True.intro⟩, step227808⟩, step227809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227810 : Forces 13 101 12 [1,6,0,8,4,0,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step227811 : Forces 13 101 12 [1,6,11,8,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step388956 : Forces 13 101 14 [1,6,0,8,4,11,0,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388957 : Forces 13 101 14 [1,6,13,8,4,11,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step425351 : Forces 13 101 15 [1,6,0,8,4,11,13,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425352 : Forces 13 101 15 [1,6,14,8,4,11,13,9,10,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step425353 : Forces 13 101 15 [1,6,0,8,4,11,13,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step388958 : Forces 13 101 14 [1,6,0,8,4,11,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step425351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388959 : Forces 13 101 14 [1,6,0,8,4,11,0,9,10,13,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step321181 : Forces 13 101 13 [1,6,0,8,4,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step388956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388958⟩, True.intro⟩, True.intro⟩, step388959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227812 : Forces 13 101 12 [1,6,0,8,4,11,0,9,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321181
  decide +kernel

theorem step388960 : Forces 13 101 14 [1,6,0,8,4,0,11,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388961 : Forces 13 101 14 [1,6,13,8,4,0,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step425354 : Forces 13 101 15 [1,6,0,8,4,13,11,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425355 : Forces 13 101 15 [1,6,14,8,4,13,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step425356 : Forces 13 101 15 [1,6,0,8,4,13,11,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step388962 : Forces 13 101 14 [1,6,0,8,4,13,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step425354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425357 : Forces 13 101 15 [1,6,0,8,4,0,11,9,10,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425358 : Forces 13 101 15 [1,6,14,8,4,0,11,9,10,13,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step425359 : Forces 13 101 15 [1,6,0,8,4,14,11,9,10,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step388963 : Forces 13 101 14 [1,6,0,8,4,0,11,9,10,13,3,2] [] Required := by
  refine splitGap ?_ step425357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425358⟩, True.intro⟩, True.intro⟩, step425359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321182 : Forces 13 101 13 [1,6,0,8,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step388960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388961⟩, True.intro⟩, True.intro⟩, step388962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227813 : Forces 13 101 12 [1,6,0,8,4,0,11,9,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321182
  decide +kernel

theorem step388964 : Forces 13 101 14 [1,6,0,8,4,0,0,9,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step388965 : Forces 13 101 14 [1,6,13,8,4,0,0,9,10,11,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step441897 : Forces 13 101 16 [1,6,0,8,4,13,0,9,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step441898 : Forces 13 101 16 [1,6,15,8,4,13,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step441899 : Forces 13 101 16 [1,6,0,8,4,13,15,9,10,11,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step425360 : Forces 13 101 15 [1,6,0,8,4,13,0,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step441897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388966 : Forces 13 101 14 [1,6,0,8,4,13,0,9,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425360
  decide +kernel

theorem step441900 : Forces 13 101 16 [1,6,0,8,4,0,13,9,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441901 : Forces 13 101 16 [1,6,15,8,4,0,13,9,10,11,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step441902 : Forces 13 101 16 [1,6,0,8,4,15,13,9,10,11,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step425361 : Forces 13 101 15 [1,6,0,8,4,0,13,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step441900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441901⟩, True.intro⟩, True.intro⟩, step441902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388967 : Forces 13 101 14 [1,6,0,8,4,0,13,9,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425361
  decide +kernel

theorem step321183 : Forces 13 101 13 [1,6,0,8,4,0,0,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step388964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388965⟩, True.intro⟩, True.intro⟩, step388966⟩, step388967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227814 : Forces 13 101 12 [1,6,0,8,4,0,0,9,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step321183
  decide +kernel

theorem step149395 : Forces 13 101 11 [1,6,0,8,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step227810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227811⟩, True.intro⟩, True.intro⟩, step227812⟩, step227813⟩, True.intro⟩, True.intro⟩, step227814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149396 : Forces 13 101 11 [1,6,0,8,4,0,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step87491 : Forces 13 101 10 [1,6,0,8,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step149391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149392⟩, True.intro⟩, True.intro⟩, step149393⟩, step149394⟩, True.intro⟩, step149395⟩, step149396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149397 : Forces 13 101 11 [1,6,0,8,4,0,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step149398 : Forces 13 101 11 [1,6,10,8,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step227815 : Forces 13 101 12 [1,6,0,8,4,10,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step227816 : Forces 13 101 12 [1,6,11,8,4,10,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step388968 : Forces 13 101 14 [1,6,0,8,4,10,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388969 : Forces 13 101 14 [1,6,13,8,4,10,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step388970 : Forces 13 101 14 [1,6,0,8,4,10,11,13,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step388971 : Forces 13 101 14 [1,6,0,8,4,10,11,0,9,13,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step321184 : Forces 13 101 13 [1,6,0,8,4,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step388968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388970⟩, True.intro⟩, step388971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227817 : Forces 13 101 12 [1,6,0,8,4,10,11,0,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321184
  decide +kernel

theorem step388972 : Forces 13 101 14 [1,6,0,8,4,10,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388973 : Forces 13 101 14 [1,6,13,8,4,10,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step441903 : Forces 13 101 16 [1,6,0,8,4,10,13,11,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441904 : Forces 13 101 16 [1,6,15,8,4,10,13,11,9,0,3,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step441905 : Forces 13 101 16 [1,6,0,8,4,10,13,11,9,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step425362 : Forces 13 101 15 [1,6,0,8,4,10,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step441903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388974 : Forces 13 101 14 [1,6,0,8,4,10,13,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step425362
  decide +kernel

theorem step388975 : Forces 13 101 14 [1,6,0,8,4,10,0,11,9,13,3,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step321185 : Forces 13 101 13 [1,6,0,8,4,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step388972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388974⟩, True.intro⟩, True.intro⟩, step388975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227818 : Forces 13 101 12 [1,6,0,8,4,10,0,11,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321185
  decide +kernel

theorem step227819 : Forces 13 101 12 [1,6,0,8,4,10,0,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149399 : Forces 13 101 11 [1,6,0,8,4,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227817⟩, step227818⟩, True.intro⟩, step227819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227820 : Forces 13 101 12 [1,6,0,8,4,0,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227821 : Forces 13 101 12 [1,6,11,8,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388976 : Forces 13 101 14 [1,6,0,8,4,11,10,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388977 : Forces 13 101 14 [1,6,13,8,4,11,10,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step388978 : Forces 13 101 14 [1,6,0,8,4,11,10,13,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step388979 : Forces 13 101 14 [1,6,0,8,4,11,10,0,9,13,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step321186 : Forces 13 101 13 [1,6,0,8,4,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step388976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388978⟩, True.intro⟩, step388979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227822 : Forces 13 101 12 [1,6,0,8,4,11,10,0,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321186
  decide +kernel

theorem step388980 : Forces 13 101 14 [1,6,0,8,4,0,10,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388981 : Forces 13 101 14 [1,6,13,8,4,0,10,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step425363 : Forces 13 101 15 [1,6,0,8,4,13,10,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425364 : Forces 13 101 15 [1,6,14,8,4,13,10,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425365 : Forces 13 101 15 [1,6,0,8,4,13,10,11,9,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step388982 : Forces 13 101 14 [1,6,0,8,4,13,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step425363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425366 : Forces 13 101 15 [1,6,0,8,4,0,10,11,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425367 : Forces 13 101 15 [1,6,14,8,4,0,10,11,9,13,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step425368 : Forces 13 101 15 [1,6,0,8,4,14,10,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step388983 : Forces 13 101 14 [1,6,0,8,4,0,10,11,9,13,3,2] [] Required := by
  refine splitGap ?_ step425366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425367⟩, True.intro⟩, True.intro⟩, step425368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321187 : Forces 13 101 13 [1,6,0,8,4,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step388980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388981⟩, True.intro⟩, True.intro⟩, step388982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227823 : Forces 13 101 12 [1,6,0,8,4,0,10,11,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321187
  decide +kernel

theorem step388984 : Forces 13 101 14 [1,6,0,8,4,0,10,0,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388985 : Forces 13 101 14 [1,6,13,8,4,0,10,0,9,11,3,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step388986 : Forces 13 101 14 [1,6,0,8,4,13,10,0,9,11,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step388987 : Forces 13 101 14 [1,6,0,8,4,0,10,13,9,11,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step321188 : Forces 13 101 13 [1,6,0,8,4,0,10,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step388984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388985⟩, True.intro⟩, True.intro⟩, step388986⟩, True.intro⟩, step388987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227824 : Forces 13 101 12 [1,6,0,8,4,0,10,0,9,11,3,2] [] Required := by
  refine advance 3 5 ?_ step321188
  decide +kernel

theorem step149400 : Forces 13 101 11 [1,6,0,8,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227821⟩, True.intro⟩, True.intro⟩, step227822⟩, True.intro⟩, step227823⟩, True.intro⟩, step227824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227825 : Forces 13 101 12 [1,6,0,8,4,0,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step227826 : Forces 13 101 12 [1,6,11,8,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step388988 : Forces 13 101 14 [1,6,0,8,4,11,0,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388989 : Forces 13 101 14 [1,6,13,8,4,11,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step388990 : Forces 13 101 14 [1,6,0,8,4,11,13,10,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step425369 : Forces 13 101 15 [1,6,0,8,4,11,0,10,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step425370 : Forces 13 101 15 [1,6,14,8,4,11,0,10,9,13,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step425371 : Forces 13 101 15 [1,6,0,8,4,11,14,10,9,13,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step388991 : Forces 13 101 14 [1,6,0,8,4,11,0,10,9,13,3,2] [] Required := by
  refine splitGap ?_ step425369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321189 : Forces 13 101 13 [1,6,0,8,4,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step388988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388990⟩, True.intro⟩, True.intro⟩, step388991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227827 : Forces 13 101 12 [1,6,0,8,4,11,0,10,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321189
  decide +kernel

theorem step388992 : Forces 13 101 14 [1,6,0,8,4,0,11,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388993 : Forces 13 101 14 [1,6,13,8,4,0,11,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step425372 : Forces 13 101 15 [1,6,0,8,4,13,11,10,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425373 : Forces 13 101 15 [1,6,14,8,4,13,11,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step425374 : Forces 13 101 15 [1,6,0,8,4,13,11,10,9,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step388994 : Forces 13 101 14 [1,6,0,8,4,13,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step425372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425375 : Forces 13 101 15 [1,6,0,8,4,0,11,10,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425376 : Forces 13 101 15 [1,6,14,8,4,0,11,10,9,13,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step425377 : Forces 13 101 15 [1,6,0,8,4,14,11,10,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step388995 : Forces 13 101 14 [1,6,0,8,4,0,11,10,9,13,3,2] [] Required := by
  refine splitGap ?_ step425375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425376⟩, True.intro⟩, True.intro⟩, step425377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321190 : Forces 13 101 13 [1,6,0,8,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step388992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388993⟩, True.intro⟩, True.intro⟩, step388994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227828 : Forces 13 101 12 [1,6,0,8,4,0,11,10,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step321190
  decide +kernel

theorem step388996 : Forces 13 101 14 [1,6,0,8,4,0,0,10,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step388997 : Forces 13 101 14 [1,6,13,8,4,0,0,10,9,11,3,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step388998 : Forces 13 101 14 [1,6,0,8,4,13,0,10,9,11,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step388999 : Forces 13 101 14 [1,6,0,8,4,0,13,10,9,11,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step321191 : Forces 13 101 13 [1,6,0,8,4,0,0,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step388996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388997⟩, True.intro⟩, True.intro⟩, step388998⟩, step388999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227829 : Forces 13 101 12 [1,6,0,8,4,0,0,10,9,11,3,2] [] Required := by
  refine advance 3 5 ?_ step321191
  decide +kernel

theorem step149401 : Forces 13 101 11 [1,6,0,8,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step227825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227826⟩, True.intro⟩, True.intro⟩, step227827⟩, step227828⟩, True.intro⟩, True.intro⟩, step227829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149402 : Forces 13 101 11 [1,6,0,8,4,0,0,0,9,10,3,2] [] Required := by
  refine priced 25 [(2,p 0x65344731439882c518828c2),(1,p 0x4d13c731431882c418820c2),(6,p 0x89e318c)] ?_
  decide +kernel

theorem step87492 : Forces 13 101 10 [1,6,0,8,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149398⟩, True.intro⟩, True.intro⟩, step149399⟩, step149400⟩, step149401⟩, True.intro⟩, step149402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87493 : Forces 13 101 10 [1,6,0,8,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42297 : Forces 13 101 9 [1,6,0,8,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87488⟩, True.intro⟩, True.intro⟩, step87489⟩, step87490⟩, step87491⟩, step87492⟩, step87493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87494 : Forces 13 101 10 [1,6,0,0,4,8,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

end Pure13L101
