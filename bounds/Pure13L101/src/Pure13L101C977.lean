import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33550 : Forces 13 101 9 [1,3,0,0,0,0,6,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step33551 : Forces 13 101 9 [1,3,8,0,0,0,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step130920 : Forces 13 101 11 [1,3,0,8,0,0,6,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step130921 : Forces 13 101 11 [1,3,10,8,0,0,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205782 : Forces 13 101 12 [1,3,0,8,10,0,6,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205783 : Forces 13 101 12 [1,3,11,8,10,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373906 : Forces 13 101 14 [1,3,0,8,10,11,6,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373907 : Forces 13 101 14 [1,3,13,8,10,11,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step437398 : Forces 13 101 16 [1,3,0,8,10,11,6,13,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437399 : Forces 13 101 16 [1,3,15,8,10,11,6,13,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step437400 : Forces 13 101 16 [1,3,0,8,10,11,6,13,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step416479 : Forces 13 101 15 [1,3,0,8,10,11,6,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step437398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373908 : Forces 13 101 14 [1,3,0,8,10,11,6,13,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416479
  decide +kernel

theorem step373909 : Forces 13 101 14 [1,3,0,8,10,11,6,0,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step296664 : Forces 13 101 13 [1,3,0,8,10,11,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373908⟩, step373909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205784 : Forces 13 101 12 [1,3,0,8,10,11,6,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296664
  decide +kernel

theorem step373910 : Forces 13 101 14 [1,3,0,8,10,0,6,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373911 : Forces 13 101 14 [1,3,13,8,10,0,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step437401 : Forces 13 101 16 [1,3,0,8,10,13,6,11,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437402 : Forces 13 101 16 [1,3,15,8,10,13,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step437403 : Forces 13 101 16 [1,3,0,8,10,13,6,11,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step416480 : Forces 13 101 15 [1,3,0,8,10,13,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step437401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373912 : Forces 13 101 14 [1,3,0,8,10,13,6,11,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416480
  decide +kernel

theorem step373913 : Forces 13 101 14 [1,3,0,8,10,0,6,11,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step296665 : Forces 13 101 13 [1,3,0,8,10,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373911⟩, True.intro⟩, True.intro⟩, step373912⟩, True.intro⟩, True.intro⟩, step373913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205785 : Forces 13 101 12 [1,3,0,8,10,0,6,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296665
  decide +kernel

theorem step373914 : Forces 13 101 14 [1,3,0,8,10,0,6,0,11,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step373915 : Forces 13 101 14 [1,3,13,8,10,0,6,0,11,5,7,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step373916 : Forces 13 101 14 [1,3,0,8,10,13,6,0,11,5,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step437404 : Forces 13 101 16 [1,3,0,8,10,0,6,13,11,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437405 : Forces 13 101 16 [1,3,15,8,10,0,6,13,11,5,7,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step437406 : Forces 13 101 16 [1,3,0,8,10,15,6,13,11,5,7,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step416481 : Forces 13 101 15 [1,3,0,8,10,0,6,13,11,5,7,2] [] Required := by
  refine splitGap ?_ step437404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437405⟩, True.intro⟩, True.intro⟩, step437406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373917 : Forces 13 101 14 [1,3,0,8,10,0,6,13,11,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416481
  decide +kernel

theorem step296666 : Forces 13 101 13 [1,3,0,8,10,0,6,0,11,5,7,2] [] Required := by
  refine splitGap ?_ step373914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373915⟩, True.intro⟩, True.intro⟩, step373916⟩, True.intro⟩, step373917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205786 : Forces 13 101 12 [1,3,0,8,10,0,6,0,11,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296666
  decide +kernel

theorem step130922 : Forces 13 101 11 [1,3,0,8,10,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205783⟩, True.intro⟩, True.intro⟩, step205784⟩, True.intro⟩, step205785⟩, step205786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205787 : Forces 13 101 12 [1,3,0,8,0,10,6,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step205788 : Forces 13 101 12 [1,3,11,8,0,10,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373918 : Forces 13 101 14 [1,3,0,8,11,10,6,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373919 : Forces 13 101 14 [1,3,13,8,11,10,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step373920 : Forces 13 101 14 [1,3,0,8,11,10,6,13,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step373921 : Forces 13 101 14 [1,3,0,8,11,10,6,0,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step296667 : Forces 13 101 13 [1,3,0,8,11,10,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373920⟩, step373921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205789 : Forces 13 101 12 [1,3,0,8,11,10,6,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296667
  decide +kernel

theorem step373922 : Forces 13 101 14 [1,3,0,8,0,10,6,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373923 : Forces 13 101 14 [1,3,13,8,0,10,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step437407 : Forces 13 101 16 [1,3,0,8,13,10,6,11,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437408 : Forces 13 101 16 [1,3,15,8,13,10,6,11,0,5,7,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step437409 : Forces 13 101 16 [1,3,0,8,13,10,6,11,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step416482 : Forces 13 101 15 [1,3,0,8,13,10,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step437407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373924 : Forces 13 101 14 [1,3,0,8,13,10,6,11,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416482
  decide +kernel

theorem step373925 : Forces 13 101 14 [1,3,0,8,0,10,6,11,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296668 : Forces 13 101 13 [1,3,0,8,0,10,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373923⟩, True.intro⟩, step373924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205790 : Forces 13 101 12 [1,3,0,8,0,10,6,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296668
  decide +kernel

theorem step205791 : Forces 13 101 12 [1,3,0,8,0,10,6,0,11,5,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step130923 : Forces 13 101 11 [1,3,0,8,0,10,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205788⟩, True.intro⟩, step205789⟩, True.intro⟩, True.intro⟩, step205790⟩, step205791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205792 : Forces 13 101 12 [1,3,0,8,0,0,6,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step205793 : Forces 13 101 12 [1,3,11,8,0,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373926 : Forces 13 101 14 [1,3,0,8,11,0,6,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373927 : Forces 13 101 14 [1,3,13,8,11,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step373928 : Forces 13 101 14 [1,3,0,8,11,13,6,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step437410 : Forces 13 101 16 [1,3,0,8,11,0,6,10,13,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437411 : Forces 13 101 16 [1,3,15,8,11,0,6,10,13,5,7,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step437412 : Forces 13 101 16 [1,3,0,8,11,15,6,10,13,5,7,2] [] Required := by
  refine collision 3 6 6 10 34 ?_
  decide +kernel

theorem step416483 : Forces 13 101 15 [1,3,0,8,11,0,6,10,13,5,7,2] [] Required := by
  refine splitGap ?_ step437410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437411⟩, True.intro⟩, True.intro⟩, step437412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373929 : Forces 13 101 14 [1,3,0,8,11,0,6,10,13,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416483
  decide +kernel

theorem step296669 : Forces 13 101 13 [1,3,0,8,11,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373927⟩, True.intro⟩, True.intro⟩, step373928⟩, True.intro⟩, True.intro⟩, step373929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205794 : Forces 13 101 12 [1,3,0,8,11,0,6,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296669
  decide +kernel

theorem step373930 : Forces 13 101 14 [1,3,0,8,0,11,6,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373931 : Forces 13 101 14 [1,3,13,8,0,11,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step437413 : Forces 13 101 16 [1,3,0,8,13,11,6,10,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437414 : Forces 13 101 16 [1,3,15,8,13,11,6,10,0,5,7,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step437415 : Forces 13 101 16 [1,3,0,8,13,11,6,10,15,5,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step416484 : Forces 13 101 15 [1,3,0,8,13,11,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step437413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373932 : Forces 13 101 14 [1,3,0,8,13,11,6,10,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416484
  decide +kernel

theorem step373933 : Forces 13 101 14 [1,3,0,8,0,11,6,10,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296670 : Forces 13 101 13 [1,3,0,8,0,11,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373931⟩, True.intro⟩, step373932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205795 : Forces 13 101 12 [1,3,0,8,0,11,6,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296670
  decide +kernel

theorem step205796 : Forces 13 101 12 [1,3,0,8,0,0,6,10,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130924 : Forces 13 101 11 [1,3,0,8,0,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step205792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205793⟩, True.intro⟩, step205794⟩, step205795⟩, True.intro⟩, True.intro⟩, step205796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205797 : Forces 13 101 12 [1,3,0,8,0,0,6,0,10,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step205798 : Forces 13 101 12 [1,3,11,8,0,0,6,0,10,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373934 : Forces 13 101 14 [1,3,0,8,11,0,6,0,10,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step373935 : Forces 13 101 14 [1,3,13,8,11,0,6,0,10,5,7,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step373936 : Forces 13 101 14 [1,3,0,8,11,13,6,0,10,5,7,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step373937 : Forces 13 101 14 [1,3,0,8,11,0,6,13,10,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step296671 : Forces 13 101 13 [1,3,0,8,11,0,6,0,10,5,7,2] [] Required := by
  refine splitGap ?_ step373934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373935⟩, True.intro⟩, True.intro⟩, step373936⟩, True.intro⟩, step373937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205799 : Forces 13 101 12 [1,3,0,8,11,0,6,0,10,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296671
  decide +kernel

theorem step373938 : Forces 13 101 14 [1,3,0,8,0,11,6,0,10,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step373939 : Forces 13 101 14 [1,3,13,8,0,11,6,0,10,5,7,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step373940 : Forces 13 101 14 [1,3,0,8,13,11,6,0,10,5,7,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step373941 : Forces 13 101 14 [1,3,0,8,0,11,6,13,10,5,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step296672 : Forces 13 101 13 [1,3,0,8,0,11,6,0,10,5,7,2] [] Required := by
  refine splitGap ?_ step373938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373939⟩, True.intro⟩, step373940⟩, True.intro⟩, True.intro⟩, step373941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205800 : Forces 13 101 12 [1,3,0,8,0,11,6,0,10,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296672
  decide +kernel

theorem step205801 : Forces 13 101 12 [1,3,0,8,0,0,6,11,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step130925 : Forces 13 101 11 [1,3,0,8,0,0,6,0,10,5,7,2] [] Required := by
  refine splitGap ?_ step205797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205798⟩, True.intro⟩, step205799⟩, step205800⟩, True.intro⟩, step205801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72222 : Forces 13 101 10 [1,3,0,8,0,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step130920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130921⟩, True.intro⟩, step130922⟩, step130923⟩, True.intro⟩, step130924⟩, step130925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33552 : Forces 13 101 9 [1,3,0,8,0,0,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step72222
  decide +kernel

theorem step130926 : Forces 13 101 11 [1,3,0,0,8,0,6,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step130927 : Forces 13 101 11 [1,3,10,0,8,0,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205802 : Forces 13 101 12 [1,3,0,10,8,0,6,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205803 : Forces 13 101 12 [1,3,11,10,8,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373942 : Forces 13 101 14 [1,3,0,10,8,11,6,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373943 : Forces 13 101 14 [1,3,13,10,8,11,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step373944 : Forces 13 101 14 [1,3,0,10,8,11,6,13,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step373945 : Forces 13 101 14 [1,3,0,10,8,11,6,0,13,5,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step296673 : Forces 13 101 13 [1,3,0,10,8,11,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373944⟩, step373945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205804 : Forces 13 101 12 [1,3,0,10,8,11,6,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296673
  decide +kernel

theorem step373946 : Forces 13 101 14 [1,3,0,10,8,0,6,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373947 : Forces 13 101 14 [1,3,13,10,8,0,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step437416 : Forces 13 101 16 [1,3,0,10,8,13,6,11,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437417 : Forces 13 101 16 [1,3,15,10,8,13,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step437418 : Forces 13 101 16 [1,3,0,10,8,13,6,11,15,5,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step416485 : Forces 13 101 15 [1,3,0,10,8,13,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step437416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373948 : Forces 13 101 14 [1,3,0,10,8,13,6,11,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416485
  decide +kernel

theorem step373949 : Forces 13 101 14 [1,3,0,10,8,0,6,11,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step296674 : Forces 13 101 13 [1,3,0,10,8,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373947⟩, True.intro⟩, True.intro⟩, step373948⟩, True.intro⟩, True.intro⟩, step373949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205805 : Forces 13 101 12 [1,3,0,10,8,0,6,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296674
  decide +kernel

theorem step373950 : Forces 13 101 14 [1,3,0,10,8,0,6,0,11,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step373951 : Forces 13 101 14 [1,3,13,10,8,0,6,0,11,5,7,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step437419 : Forces 13 101 16 [1,3,0,10,8,13,6,0,11,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step437420 : Forces 13 101 16 [1,3,15,10,8,13,6,0,11,5,7,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step437421 : Forces 13 101 16 [1,3,0,10,8,13,6,15,11,5,7,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step416486 : Forces 13 101 15 [1,3,0,10,8,13,6,0,11,5,7,2] [] Required := by
  refine splitGap ?_ step437419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373952 : Forces 13 101 14 [1,3,0,10,8,13,6,0,11,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416486
  decide +kernel

theorem step437422 : Forces 13 101 16 [1,3,0,10,8,0,6,13,11,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437423 : Forces 13 101 16 [1,3,15,10,8,0,6,13,11,5,7,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step437424 : Forces 13 101 16 [1,3,0,10,8,15,6,13,11,5,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step416487 : Forces 13 101 15 [1,3,0,10,8,0,6,13,11,5,7,2] [] Required := by
  refine splitGap ?_ step437422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437423⟩, True.intro⟩, True.intro⟩, step437424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373953 : Forces 13 101 14 [1,3,0,10,8,0,6,13,11,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416487
  decide +kernel

theorem step296675 : Forces 13 101 13 [1,3,0,10,8,0,6,0,11,5,7,2] [] Required := by
  refine splitGap ?_ step373950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373951⟩, True.intro⟩, True.intro⟩, step373952⟩, True.intro⟩, step373953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205806 : Forces 13 101 12 [1,3,0,10,8,0,6,0,11,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296675
  decide +kernel

theorem step130928 : Forces 13 101 11 [1,3,0,10,8,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205803⟩, True.intro⟩, True.intro⟩, step205804⟩, True.intro⟩, step205805⟩, step205806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205807 : Forces 13 101 12 [1,3,0,0,8,10,6,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step205808 : Forces 13 101 12 [1,3,11,0,8,10,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373954 : Forces 13 101 14 [1,3,0,11,8,10,6,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373955 : Forces 13 101 14 [1,3,13,11,8,10,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step373956 : Forces 13 101 14 [1,3,0,11,8,10,6,13,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step373957 : Forces 13 101 14 [1,3,0,11,8,10,6,0,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step296676 : Forces 13 101 13 [1,3,0,11,8,10,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373956⟩, step373957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205809 : Forces 13 101 12 [1,3,0,11,8,10,6,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296676
  decide +kernel

theorem step373958 : Forces 13 101 14 [1,3,0,0,8,10,6,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step373959 : Forces 13 101 14 [1,3,13,0,8,10,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step437425 : Forces 13 101 16 [1,3,0,13,8,10,6,11,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437426 : Forces 13 101 16 [1,3,15,13,8,10,6,11,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step437427 : Forces 13 101 16 [1,3,0,13,8,10,6,11,15,5,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step416488 : Forces 13 101 15 [1,3,0,13,8,10,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step437425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373960 : Forces 13 101 14 [1,3,0,13,8,10,6,11,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416488
  decide +kernel

theorem step373961 : Forces 13 101 14 [1,3,0,0,8,10,6,11,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296677 : Forces 13 101 13 [1,3,0,0,8,10,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373959⟩, step373960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205810 : Forces 13 101 12 [1,3,0,0,8,10,6,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296677
  decide +kernel

theorem step205811 : Forces 13 101 12 [1,3,0,0,8,10,6,0,11,5,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step130929 : Forces 13 101 11 [1,3,0,0,8,10,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205808⟩, step205809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205810⟩, step205811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205812 : Forces 13 101 12 [1,3,0,0,8,0,6,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step205813 : Forces 13 101 12 [1,3,11,0,8,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373962 : Forces 13 101 14 [1,3,0,11,8,0,6,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373963 : Forces 13 101 14 [1,3,13,11,8,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step373964 : Forces 13 101 14 [1,3,0,11,8,13,6,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step437428 : Forces 13 101 16 [1,3,0,11,8,0,6,10,13,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437429 : Forces 13 101 16 [1,3,15,11,8,0,6,10,13,5,7,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step437430 : Forces 13 101 16 [1,3,0,11,8,15,6,10,13,5,7,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step416489 : Forces 13 101 15 [1,3,0,11,8,0,6,10,13,5,7,2] [] Required := by
  refine splitGap ?_ step437428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437429⟩, True.intro⟩, True.intro⟩, step437430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373965 : Forces 13 101 14 [1,3,0,11,8,0,6,10,13,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416489
  decide +kernel

theorem step296678 : Forces 13 101 13 [1,3,0,11,8,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373963⟩, True.intro⟩, True.intro⟩, step373964⟩, True.intro⟩, True.intro⟩, step373965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205814 : Forces 13 101 12 [1,3,0,11,8,0,6,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296678
  decide +kernel

theorem step373966 : Forces 13 101 14 [1,3,0,0,8,11,6,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step373967 : Forces 13 101 14 [1,3,13,0,8,11,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step437431 : Forces 13 101 16 [1,3,0,13,8,11,6,10,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437432 : Forces 13 101 16 [1,3,15,13,8,11,6,10,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step437433 : Forces 13 101 16 [1,3,0,13,8,11,6,10,15,5,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step416490 : Forces 13 101 15 [1,3,0,13,8,11,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step437431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373968 : Forces 13 101 14 [1,3,0,13,8,11,6,10,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416490
  decide +kernel

theorem step373969 : Forces 13 101 14 [1,3,0,0,8,11,6,10,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296679 : Forces 13 101 13 [1,3,0,0,8,11,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373967⟩, step373968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205815 : Forces 13 101 12 [1,3,0,0,8,11,6,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296679
  decide +kernel

theorem step205816 : Forces 13 101 12 [1,3,0,0,8,0,6,10,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130930 : Forces 13 101 11 [1,3,0,0,8,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step205812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205813⟩, step205814⟩, True.intro⟩, step205815⟩, True.intro⟩, True.intro⟩, step205816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130931 : Forces 13 101 11 [1,3,0,0,8,0,6,0,10,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step72223 : Forces 13 101 10 [1,3,0,0,8,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step130926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130927⟩, step130928⟩, True.intro⟩, step130929⟩, True.intro⟩, step130930⟩, step130931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33553 : Forces 13 101 9 [1,3,0,0,8,0,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step72223
  decide +kernel

theorem step33554 : Forces 13 101 9 [1,3,0,0,0,8,6,0,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step33555 : Forces 13 101 9 [1,3,0,0,0,0,6,8,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step33556 : Forces 13 101 9 [1,3,0,0,0,0,6,0,8,5,7,2] [] Required := by
  refine priced 5 [(1,p 0xa92838f3cb24418818c2),(1,p 0x6962108)] ?_
  decide +kernel

theorem step14738 : Forces 13 101 8 [1,3,0,0,0,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step33550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33551⟩, step33552⟩, step33553⟩, step33554⟩, True.intro⟩, step33555⟩, step33556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14739 : Forces 13 101 8 [1,3,0,0,0,0,0,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step33557 : Forces 13 101 9 [1,3,7,0,0,0,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step33558 : Forces 13 101 9 [1,3,7,8,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step72224 : Forces 13 101 10 [1,3,7,0,8,0,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step72225 : Forces 13 101 10 [1,3,7,9,8,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step296680 : Forces 13 101 13 [1,3,7,0,8,9,0,6,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296681 : Forces 13 101 13 [1,3,7,12,8,9,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373970 : Forces 13 101 14 [1,3,7,0,8,9,12,6,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373971 : Forces 13 101 14 [1,3,7,13,8,9,12,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step373972 : Forces 13 101 14 [1,3,7,0,8,9,12,6,13,5,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step373973 : Forces 13 101 14 [1,3,7,0,8,9,12,6,0,5,13,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step296682 : Forces 13 101 13 [1,3,7,0,8,9,12,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step373970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373972⟩, True.intro⟩, step373973⟩, True.intro⟩
  decide +kernel

theorem step296683 : Forces 13 101 13 [1,3,7,0,8,9,0,6,12,5,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step296684 : Forces 13 101 13 [1,3,7,0,8,9,0,6,0,5,12,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step205817 : Forces 13 101 12 [1,3,7,0,8,9,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step296680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296681⟩, True.intro⟩, True.intro⟩, step296682⟩, True.intro⟩, step296683⟩, True.intro⟩, step296684⟩, True.intro⟩
  decide +kernel

theorem step130932 : Forces 13 101 11 [1,3,7,0,8,9,0,6,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205817
  decide +kernel

theorem step72226 : Forces 13 101 10 [1,3,7,0,8,9,0,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130932
  decide +kernel

theorem step296685 : Forces 13 101 13 [1,3,7,0,8,0,9,6,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296686 : Forces 13 101 13 [1,3,7,12,8,0,9,6,0,5,0,2] [] Required := by
  refine priced 10004 [(313,p 0x3262d464a4a0524e4483143188),(937,p 0x3262d454a4a0524e4483143188),(313,p 0x19316a2a5250292722318a)] ?_
  decide +kernel

theorem step373974 : Forces 13 101 14 [1,3,7,0,8,12,9,6,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373975 : Forces 13 101 14 [1,3,7,13,8,12,9,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step373976 : Forces 13 101 14 [1,3,7,0,8,12,9,6,13,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a068a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step373977 : Forces 13 101 14 [1,3,7,0,8,12,9,6,0,5,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step296687 : Forces 13 101 13 [1,3,7,0,8,12,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step373974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373976⟩, True.intro⟩, step373977⟩, True.intro⟩
  decide +kernel

theorem step296688 : Forces 13 101 13 [1,3,7,0,8,0,9,6,12,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step373978 : Forces 13 101 14 [1,3,7,0,8,0,9,6,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step373979 : Forces 13 101 14 [1,3,7,13,8,0,9,6,0,5,12,2] [] Required := by
  refine priced 10000 [(1667,p 0x1529281e318a),(1666,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446191 : Forces 13 101 17 [1,3,7,0,8,13,9,6,0,5,12,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step450625 : Forces 13 101 19 [1,3,7,16,8,13,9,6,0,5,12,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450626 : Forces 13 101 19 [1,3,7,16,8,13,9,6,18,5,12,2] [] Required := by
  refine collision 3 6 8 12 37 ?_
  decide +kernel

theorem step449736 : Forces 13 101 18 [1,3,7,16,8,13,9,6,0,5,12,2] [] Required := by
  refine splitGap ?_ step450625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446192 : Forces 13 101 17 [1,3,7,16,8,13,9,6,0,5,12,2] [] Required := by
  refine advance 9 11 ?_ step449736
  decide +kernel

theorem step446193 : Forces 13 101 17 [1,3,7,0,8,13,9,6,16,5,12,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step437434 : Forces 13 101 16 [1,3,7,0,8,13,9,6,0,5,12,2] [] Required := by
  refine splitGap ?_ step446191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416491 : Forces 13 101 15 [1,3,7,0,8,13,9,6,0,5,12,2] [] Required := by
  refine advance 6 8 ?_ step437434
  decide +kernel

theorem step373980 : Forces 13 101 14 [1,3,7,0,8,13,9,6,0,5,12,2] [] Required := by
  refine advance 10 12 ?_ step416491
  decide +kernel

theorem step373981 : Forces 13 101 14 [1,3,7,0,8,0,9,6,13,5,12,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step296689 : Forces 13 101 13 [1,3,7,0,8,0,9,6,0,5,12,2] [] Required := by
  refine splitGap ?_ step373978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373979⟩, True.intro⟩, step373980⟩, True.intro⟩, True.intro⟩, step373981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205818 : Forces 13 101 12 [1,3,7,0,8,0,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step296685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296686⟩, True.intro⟩, step296687⟩, True.intro⟩, True.intro⟩, step296688⟩, True.intro⟩, step296689⟩, True.intro⟩
  decide +kernel

theorem step130933 : Forces 13 101 11 [1,3,7,0,8,0,9,6,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205818
  decide +kernel

theorem step72227 : Forces 13 101 10 [1,3,7,0,8,0,9,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130933
  decide +kernel

theorem step72228 : Forces 13 101 10 [1,3,7,0,8,0,0,6,9,5,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step72229 : Forces 13 101 10 [1,3,7,0,8,0,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33559 : Forces 13 101 9 [1,3,7,0,8,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72225⟩, True.intro⟩, step72226⟩, step72227⟩, True.intro⟩, step72228⟩, True.intro⟩, step72229⟩, True.intro⟩
  decide +kernel

theorem step72230 : Forces 13 101 10 [1,3,7,0,0,8,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step72231 : Forces 13 101 10 [1,3,7,9,0,8,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step296690 : Forces 13 101 13 [1,3,7,0,9,8,0,6,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296691 : Forces 13 101 13 [1,3,7,12,9,8,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373982 : Forces 13 101 14 [1,3,7,0,9,8,12,6,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373983 : Forces 13 101 14 [1,3,7,13,9,8,12,6,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step373984 : Forces 13 101 14 [1,3,7,0,9,8,12,6,13,5,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step373985 : Forces 13 101 14 [1,3,7,0,9,8,12,6,0,5,13,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step296692 : Forces 13 101 13 [1,3,7,0,9,8,12,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step373982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373984⟩, True.intro⟩, step373985⟩, True.intro⟩
  decide +kernel

theorem step296693 : Forces 13 101 13 [1,3,7,0,9,8,0,6,12,5,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step296694 : Forces 13 101 13 [1,3,7,0,9,8,0,6,0,5,12,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step205819 : Forces 13 101 12 [1,3,7,0,9,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step296690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296691⟩, True.intro⟩, True.intro⟩, step296692⟩, True.intro⟩, step296693⟩, True.intro⟩, step296694⟩, True.intro⟩
  decide +kernel

theorem step130934 : Forces 13 101 11 [1,3,7,0,9,8,0,6,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205819
  decide +kernel

theorem step72232 : Forces 13 101 10 [1,3,7,0,9,8,0,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130934
  decide +kernel

theorem step72233 : Forces 13 101 10 [1,3,7,0,0,8,9,6,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51529281e58841842082102),(1,p 0xc98b51529281a2108),(2,p 0x294a)] ?_
  decide +kernel

theorem step72234 : Forces 13 101 10 [1,3,7,0,0,8,0,6,9,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step72235 : Forces 13 101 10 [1,3,7,0,0,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33560 : Forces 13 101 9 [1,3,7,0,0,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72231⟩, step72232⟩, True.intro⟩, step72233⟩, True.intro⟩, step72234⟩, True.intro⟩, step72235⟩, True.intro⟩
  decide +kernel

theorem step72236 : Forces 13 101 10 [1,3,7,0,0,0,8,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step72237 : Forces 13 101 10 [1,3,7,9,0,0,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step296695 : Forces 13 101 13 [1,3,7,0,9,0,8,6,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296696 : Forces 13 101 13 [1,3,7,12,9,0,8,6,0,5,0,2] [] Required := by
  refine priced 10004 [(313,p 0x3262d464a4a0524e4483143188),(937,p 0x3262d454a4a0524e4483143188),(313,p 0x19316a2a5250292722318a)] ?_
  decide +kernel

theorem step373986 : Forces 13 101 14 [1,3,7,0,9,12,8,6,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373987 : Forces 13 101 14 [1,3,7,13,9,12,8,6,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step373988 : Forces 13 101 14 [1,3,7,0,9,12,8,6,13,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a068a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step373989 : Forces 13 101 14 [1,3,7,0,9,12,8,6,0,5,13,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step296697 : Forces 13 101 13 [1,3,7,0,9,12,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step373986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373988⟩, True.intro⟩, step373989⟩, True.intro⟩
  decide +kernel

theorem step296698 : Forces 13 101 13 [1,3,7,0,9,0,8,6,12,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step296699 : Forces 13 101 13 [1,3,7,0,9,0,8,6,0,5,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step205820 : Forces 13 101 12 [1,3,7,0,9,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step296695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296696⟩, True.intro⟩, step296697⟩, True.intro⟩, True.intro⟩, step296698⟩, True.intro⟩, step296699⟩, True.intro⟩
  decide +kernel

theorem step130935 : Forces 13 101 11 [1,3,7,0,9,0,8,6,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205820
  decide +kernel

theorem step72238 : Forces 13 101 10 [1,3,7,0,9,0,8,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130935
  decide +kernel

theorem step72239 : Forces 13 101 10 [1,3,7,0,0,9,8,6,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51529281e58841842082102),(1,p 0xc98b51529281a2108),(2,p 0x294a)] ?_
  decide +kernel

theorem step72240 : Forces 13 101 10 [1,3,7,0,0,0,8,6,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step72241 : Forces 13 101 10 [1,3,7,0,0,0,8,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33561 : Forces 13 101 9 [1,3,7,0,0,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72237⟩, step72238⟩, step72239⟩, True.intro⟩, True.intro⟩, step72240⟩, True.intro⟩, step72241⟩, True.intro⟩
  decide +kernel

theorem step33562 : Forces 13 101 9 [1,3,7,0,0,0,0,6,8,5,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692689e68a41842082102),(834,p 0x3262d431692279a58841842082102),(2500,p 0x79a294a)] ?_
  decide +kernel

theorem step33563 : Forces 13 101 9 [1,3,7,0,0,0,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14740 : Forces 13 101 8 [1,3,7,0,0,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step33557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33558⟩, step33559⟩, step33560⟩, step33561⟩, True.intro⟩, step33562⟩, True.intro⟩, step33563⟩, True.intro⟩
  decide +kernel

end Pure13L101
