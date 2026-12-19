import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95756 : Forces 13 101 10 [3,1,0,0,0,0,5,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step95757 : Forces 13 101 10 [3,1,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step160378 : Forces 13 101 11 [3,1,0,9,0,0,5,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step160379 : Forces 13 101 11 [3,1,10,9,0,0,5,0,0,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x134c841c79a2948)] ?_
  decide +kernel

theorem step244922 : Forces 13 101 12 [3,1,0,9,10,0,5,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244923 : Forces 13 101 12 [3,1,11,9,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340946 : Forces 13 101 13 [3,1,0,9,10,11,5,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step340947 : Forces 13 101 13 [3,1,12,9,10,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430475 : Forces 13 101 15 [3,1,0,9,10,11,5,12,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430476 : Forces 13 101 15 [3,1,14,9,10,11,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430477 : Forces 13 101 15 [3,1,0,9,10,11,5,12,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step399763 : Forces 13 101 14 [3,1,0,9,10,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step430475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340948 : Forces 13 101 13 [3,1,0,9,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399763
  decide +kernel

theorem step340949 : Forces 13 101 13 [3,1,0,9,10,11,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step244924 : Forces 13 101 12 [3,1,0,9,10,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step340946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340948⟩, step340949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340950 : Forces 13 101 13 [3,1,0,9,10,0,5,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340951 : Forces 13 101 13 [3,1,12,9,10,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430478 : Forces 13 101 15 [3,1,0,9,10,12,5,11,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430479 : Forces 13 101 15 [3,1,14,9,10,12,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430480 : Forces 13 101 15 [3,1,0,9,10,12,5,11,14,7,6,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step399764 : Forces 13 101 14 [3,1,0,9,10,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step430478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340952 : Forces 13 101 13 [3,1,0,9,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399764
  decide +kernel

theorem step340953 : Forces 13 101 13 [3,1,0,9,10,0,5,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step244925 : Forces 13 101 12 [3,1,0,9,10,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step340950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340951⟩, True.intro⟩, True.intro⟩, step340952⟩, True.intro⟩, True.intro⟩, step340953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340954 : Forces 13 101 13 [3,1,0,9,10,0,5,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340955 : Forces 13 101 13 [3,1,12,9,10,0,5,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430481 : Forces 13 101 15 [3,1,0,9,10,12,5,0,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430482 : Forces 13 101 15 [3,1,14,9,10,12,5,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430483 : Forces 13 101 15 [3,1,0,9,10,12,5,14,11,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step399765 : Forces 13 101 14 [3,1,0,9,10,12,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step430481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340956 : Forces 13 101 13 [3,1,0,9,10,12,5,0,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399765
  decide +kernel

theorem step340957 : Forces 13 101 13 [3,1,0,9,10,0,5,12,11,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step244926 : Forces 13 101 12 [3,1,0,9,10,0,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step340954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340955⟩, True.intro⟩, True.intro⟩, step340956⟩, True.intro⟩, step340957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160380 : Forces 13 101 11 [3,1,0,9,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step244922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244923⟩, True.intro⟩, True.intro⟩, step244924⟩, True.intro⟩, step244925⟩, step244926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160381 : Forces 13 101 11 [3,1,0,9,0,10,5,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step160382 : Forces 13 101 11 [3,1,0,9,0,0,5,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step244927 : Forces 13 101 12 [3,1,0,9,0,0,5,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244928 : Forces 13 101 12 [3,1,11,9,0,0,5,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340958 : Forces 13 101 13 [3,1,0,9,11,0,5,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340959 : Forces 13 101 13 [3,1,12,9,11,0,5,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step340960 : Forces 13 101 13 [3,1,0,9,11,12,5,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step340961 : Forces 13 101 13 [3,1,0,9,11,0,5,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244929 : Forces 13 101 12 [3,1,0,9,11,0,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step340958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340959⟩, True.intro⟩, True.intro⟩, step340960⟩, True.intro⟩, step340961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340962 : Forces 13 101 13 [3,1,0,9,0,11,5,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340963 : Forces 13 101 13 [3,1,12,9,0,11,5,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step340964 : Forces 13 101 13 [3,1,0,9,12,11,5,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step340965 : Forces 13 101 13 [3,1,0,9,0,11,5,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244930 : Forces 13 101 12 [3,1,0,9,0,11,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step340962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340963⟩, True.intro⟩, step340964⟩, True.intro⟩, True.intro⟩, step340965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244931 : Forces 13 101 12 [3,1,0,9,0,0,5,11,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160383 : Forces 13 101 11 [3,1,0,9,0,0,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step244927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244928⟩, True.intro⟩, step244929⟩, step244930⟩, True.intro⟩, step244931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95758 : Forces 13 101 10 [3,1,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step160378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160379⟩, True.intro⟩, step160380⟩, step160381⟩, True.intro⟩, step160382⟩, step160383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160384 : Forces 13 101 11 [3,1,0,0,9,0,5,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step160385 : Forces 13 101 11 [3,1,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0xca6420e3c731458841842082102),(1,p 0xaa2420e3c63142908),(2,p 0x2689083863182108)] ?_
  decide +kernel

theorem step244932 : Forces 13 101 12 [3,1,0,10,9,0,5,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244933 : Forces 13 101 12 [3,1,11,10,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340966 : Forces 13 101 13 [3,1,0,10,9,11,5,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step340967 : Forces 13 101 13 [3,1,12,10,9,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430484 : Forces 13 101 15 [3,1,0,10,9,11,5,12,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430485 : Forces 13 101 15 [3,1,14,10,9,11,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450868 : Forces 13 101 19 [3,1,0,10,9,11,5,12,14,7,6,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450869 : Forces 13 101 19 [3,1,18,10,9,11,5,12,14,7,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step450463 : Forces 13 101 18 [3,1,0,10,9,11,5,12,14,7,6,2] [] Required := by
  refine splitGap ?_ step450868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449033 : Forces 13 101 17 [3,1,0,10,9,11,5,12,14,7,6,2] [] Required := by
  refine advance 6 8 ?_ step450463
  decide +kernel

theorem step443743 : Forces 13 101 16 [3,1,0,10,9,11,5,12,14,7,6,2] [] Required := by
  refine advance 5 7 ?_ step449033
  decide +kernel

theorem step430486 : Forces 13 101 15 [3,1,0,10,9,11,5,12,14,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443743
  decide +kernel

theorem step399766 : Forces 13 101 14 [3,1,0,10,9,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step430484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340968 : Forces 13 101 13 [3,1,0,10,9,11,5,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399766
  decide +kernel

theorem step340969 : Forces 13 101 13 [3,1,0,10,9,11,5,0,12,7,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step244934 : Forces 13 101 12 [3,1,0,10,9,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step340966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340968⟩, step340969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340970 : Forces 13 101 13 [3,1,0,10,9,0,5,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340971 : Forces 13 101 13 [3,1,12,10,9,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430487 : Forces 13 101 15 [3,1,0,10,9,12,5,11,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430488 : Forces 13 101 15 [3,1,14,10,9,12,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430489 : Forces 13 101 15 [3,1,0,10,9,12,5,11,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step399767 : Forces 13 101 14 [3,1,0,10,9,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step430487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340972 : Forces 13 101 13 [3,1,0,10,9,12,5,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399767
  decide +kernel

theorem step340973 : Forces 13 101 13 [3,1,0,10,9,0,5,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step244935 : Forces 13 101 12 [3,1,0,10,9,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step340970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340971⟩, True.intro⟩, True.intro⟩, step340972⟩, True.intro⟩, True.intro⟩, step340973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340974 : Forces 13 101 13 [3,1,0,10,9,0,5,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340975 : Forces 13 101 13 [3,1,12,10,9,0,5,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step340976 : Forces 13 101 13 [3,1,0,10,9,12,5,0,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step340977 : Forces 13 101 13 [3,1,0,10,9,0,5,12,11,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step244936 : Forces 13 101 12 [3,1,0,10,9,0,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step340974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340975⟩, True.intro⟩, True.intro⟩, step340976⟩, True.intro⟩, step340977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160386 : Forces 13 101 11 [3,1,0,10,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step244932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244933⟩, True.intro⟩, True.intro⟩, step244934⟩, True.intro⟩, step244935⟩, step244936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160387 : Forces 13 101 11 [3,1,0,0,9,10,5,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step160388 : Forces 13 101 11 [3,1,0,0,9,0,5,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step244937 : Forces 13 101 12 [3,1,0,0,9,0,5,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244938 : Forces 13 101 12 [3,1,11,0,9,0,5,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340978 : Forces 13 101 13 [3,1,0,11,9,0,5,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340979 : Forces 13 101 13 [3,1,12,11,9,0,5,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step340980 : Forces 13 101 13 [3,1,0,11,9,12,5,0,10,7,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step340981 : Forces 13 101 13 [3,1,0,11,9,0,5,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244939 : Forces 13 101 12 [3,1,0,11,9,0,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step340978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340979⟩, True.intro⟩, True.intro⟩, step340980⟩, True.intro⟩, step340981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244940 : Forces 13 101 12 [3,1,0,0,9,11,5,0,10,7,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step244941 : Forces 13 101 12 [3,1,0,0,9,0,5,11,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160389 : Forces 13 101 11 [3,1,0,0,9,0,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step244937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244938⟩, step244939⟩, True.intro⟩, step244940⟩, True.intro⟩, step244941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95759 : Forces 13 101 10 [3,1,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step160384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160385⟩, step160386⟩, True.intro⟩, step160387⟩, True.intro⟩, step160388⟩, step160389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160390 : Forces 13 101 11 [3,1,0,0,0,9,5,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step160391 : Forces 13 101 11 [3,1,10,0,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step244942 : Forces 13 101 12 [3,1,0,10,0,9,5,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step244943 : Forces 13 101 12 [3,1,11,10,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340982 : Forces 13 101 13 [3,1,0,10,11,9,5,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step340983 : Forces 13 101 13 [3,1,12,10,11,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449034 : Forces 13 101 17 [3,1,0,10,11,9,5,12,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449035 : Forces 13 101 17 [3,1,16,10,11,9,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step449036 : Forces 13 101 17 [3,1,0,10,11,9,5,12,16,7,6,2] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step443744 : Forces 13 101 16 [3,1,0,10,11,9,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step449034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430490 : Forces 13 101 15 [3,1,0,10,11,9,5,12,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443744
  decide +kernel

theorem step399768 : Forces 13 101 14 [3,1,0,10,11,9,5,12,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step430490
  decide +kernel

theorem step340984 : Forces 13 101 13 [3,1,0,10,11,9,5,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399768
  decide +kernel

theorem step340985 : Forces 13 101 13 [3,1,0,10,11,9,5,0,12,7,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step244944 : Forces 13 101 12 [3,1,0,10,11,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step340982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340984⟩, step340985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244945 : Forces 13 101 12 [3,1,0,10,0,9,5,11,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x4a5214a50e18c4),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step340986 : Forces 13 101 13 [3,1,0,10,0,9,5,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340987 : Forces 13 101 13 [3,1,12,10,0,9,5,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step340988 : Forces 13 101 13 [3,1,0,10,12,9,5,0,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step340989 : Forces 13 101 13 [3,1,0,10,0,9,5,12,11,7,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step244946 : Forces 13 101 12 [3,1,0,10,0,9,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step340986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340987⟩, True.intro⟩, step340988⟩, True.intro⟩, True.intro⟩, step340989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160392 : Forces 13 101 11 [3,1,0,10,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step244942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244943⟩, True.intro⟩, step244944⟩, True.intro⟩, True.intro⟩, step244945⟩, step244946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160393 : Forces 13 101 11 [3,1,0,0,10,9,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step160394 : Forces 13 101 11 [3,1,0,0,0,9,5,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step160395 : Forces 13 101 11 [3,1,0,0,0,9,5,0,10,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step95760 : Forces 13 101 10 [3,1,0,0,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step160390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160391⟩, step160392⟩, step160393⟩, True.intro⟩, True.intro⟩, step160394⟩, step160395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160396 : Forces 13 101 11 [3,1,0,0,0,0,5,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step160397 : Forces 13 101 11 [3,1,10,0,0,0,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step244947 : Forces 13 101 12 [3,1,0,10,0,0,5,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step244948 : Forces 13 101 12 [3,1,11,10,0,0,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340990 : Forces 13 101 13 [3,1,0,10,11,0,5,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340991 : Forces 13 101 13 [3,1,12,10,11,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449037 : Forces 13 101 17 [3,1,0,10,11,12,5,9,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449038 : Forces 13 101 17 [3,1,16,10,11,12,5,9,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step449039 : Forces 13 101 17 [3,1,0,10,11,12,5,9,16,7,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step443745 : Forces 13 101 16 [3,1,0,10,11,12,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step449037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430491 : Forces 13 101 15 [3,1,0,10,11,12,5,9,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443745
  decide +kernel

theorem step399769 : Forces 13 101 14 [3,1,0,10,11,12,5,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step430491
  decide +kernel

theorem step340992 : Forces 13 101 13 [3,1,0,10,11,12,5,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399769
  decide +kernel

theorem step340993 : Forces 13 101 13 [3,1,0,10,11,0,5,9,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step244949 : Forces 13 101 12 [3,1,0,10,11,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step340990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340991⟩, True.intro⟩, True.intro⟩, step340992⟩, True.intro⟩, True.intro⟩, step340993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244950 : Forces 13 101 12 [3,1,0,10,0,11,5,9,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x4a5214a50e18c4),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step244951 : Forces 13 101 12 [3,1,0,10,0,0,5,9,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160398 : Forces 13 101 11 [3,1,0,10,0,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step244947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244948⟩, True.intro⟩, step244949⟩, step244950⟩, True.intro⟩, True.intro⟩, step244951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244952 : Forces 13 101 12 [3,1,0,0,10,0,5,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step244953 : Forces 13 101 12 [3,1,11,0,10,0,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step340994 : Forces 13 101 13 [3,1,0,11,10,0,5,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340995 : Forces 13 101 13 [3,1,12,11,10,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step449040 : Forces 13 101 17 [3,1,0,11,10,12,5,9,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449041 : Forces 13 101 17 [3,1,16,11,10,12,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step449042 : Forces 13 101 17 [3,1,0,11,10,12,5,9,16,7,6,2] [] Required := by
  refine collision 3 7 7 11 38 ?_
  decide +kernel

theorem step443746 : Forces 13 101 16 [3,1,0,11,10,12,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step449040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430492 : Forces 13 101 15 [3,1,0,11,10,12,5,9,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step443746
  decide +kernel

theorem step399770 : Forces 13 101 14 [3,1,0,11,10,12,5,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step430492
  decide +kernel

theorem step340996 : Forces 13 101 13 [3,1,0,11,10,12,5,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step399770
  decide +kernel

theorem step340997 : Forces 13 101 13 [3,1,0,11,10,0,5,9,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step244954 : Forces 13 101 12 [3,1,0,11,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step340994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340995⟩, True.intro⟩, True.intro⟩, step340996⟩, True.intro⟩, True.intro⟩, step340997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244955 : Forces 13 101 12 [3,1,0,0,10,11,5,9,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x94a448e18c4),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step244956 : Forces 13 101 12 [3,1,0,0,10,0,5,9,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160399 : Forces 13 101 11 [3,1,0,0,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step244952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244953⟩, step244954⟩, True.intro⟩, step244955⟩, True.intro⟩, True.intro⟩, step244956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160400 : Forces 13 101 11 [3,1,0,0,0,10,5,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step160401 : Forces 13 101 11 [3,1,0,0,0,0,5,9,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step95761 : Forces 13 101 10 [3,1,0,0,0,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step160396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160397⟩, step160398⟩, step160399⟩, step160400⟩, True.intro⟩, True.intro⟩, step160401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95762 : Forces 13 101 10 [3,1,0,0,0,0,5,0,9,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step46666 : Forces 13 101 9 [3,1,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step95756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95757⟩, step95758⟩, step95759⟩, step95760⟩, True.intro⟩, step95761⟩, step95762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20402 : Forces 13 101 8 [3,1,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step46666
  decide +kernel

theorem step9184 : Forces 13 101 7 [3,1,0,0,0,0,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f2c518828c2),(1,p 0x32cb24a504d13cd24418820c2),(1,p 0x32ca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step9185 : Forces 13 101 7 [3,1,6,0,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(385,p 0x1965931282a9a268c41862082902),(192,p 0x196552928268a258a41852082102),(385,p 0x1965529282689e58841842082102),(192,p 0x1965529282689a58841842082102),(1538,p 0x65525291e6962108),(385,p 0x195494a479a294a),(385,p 0x294a1a294a)] ?_
  decide +kernel

theorem step20403 : Forces 13 101 8 [3,1,0,6,0,0,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step20404 : Forces 13 101 8 [3,1,7,6,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step20405 : Forces 13 101 8 [3,1,0,6,7,0,0,5,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2c9894154c8314418834618828c2),(1,p 0xcb2c98941344831439882c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step46667 : Forces 13 101 9 [3,1,0,6,0,7,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46668 : Forces 13 101 9 [3,1,8,6,0,7,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step46669 : Forces 13 101 9 [3,1,0,6,8,7,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step95763 : Forces 13 101 10 [3,1,0,6,0,7,8,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95764 : Forces 13 101 10 [3,1,9,6,0,7,8,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95765 : Forces 13 101 10 [3,1,0,6,9,7,8,5,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step95766 : Forces 13 101 10 [3,1,0,6,0,7,8,5,9,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step160402 : Forces 13 101 11 [3,1,0,6,0,7,8,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160403 : Forces 13 101 11 [3,1,10,6,0,7,8,5,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step160404 : Forces 13 101 11 [3,1,0,6,10,7,8,5,0,9,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160405 : Forces 13 101 11 [3,1,0,6,0,7,8,5,10,9,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step244957 : Forces 13 101 12 [3,1,0,6,0,7,8,5,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step244958 : Forces 13 101 12 [3,1,11,6,0,7,8,5,0,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step244959 : Forces 13 101 12 [3,1,0,6,11,7,8,5,0,9,10,2] [] Required := by
  refine priced 10000 [(556,p 0xc96940a49c4a4c2c518828c2),(555,p 0x64a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step244960 : Forces 13 101 12 [3,1,0,6,0,7,8,5,11,9,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step160406 : Forces 13 101 11 [3,1,0,6,0,7,8,5,0,9,10,2] [] Required := by
  refine splitGap ?_ step244957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244958⟩, True.intro⟩, step244959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95767 : Forces 13 101 10 [3,1,0,6,0,7,8,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step160402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160403⟩, True.intro⟩, step160404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160405⟩, True.intro⟩, step160406⟩, True.intro⟩
  decide +kernel

theorem step160407 : Forces 13 101 11 [3,1,0,6,0,7,8,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step160408 : Forces 13 101 11 [3,1,10,6,0,7,8,5,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160409 : Forces 13 101 11 [3,1,0,6,10,7,8,5,0,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0x32c98940a49c4a4c34618830c2),(334,p 0x32c98940949c4a4c2c518828c2),(333,p 0x32c96940949c4a4c2c518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step160410 : Forces 13 101 11 [3,1,0,6,0,7,8,5,10,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step340998 : Forces 13 101 13 [3,1,0,6,0,7,8,5,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step340999 : Forces 13 101 13 [3,1,12,6,0,7,8,5,0,10,9,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step341000 : Forces 13 101 13 [3,1,0,6,12,7,8,5,0,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step341001 : Forces 13 101 13 [3,1,0,6,0,7,8,5,12,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step244961 : Forces 13 101 12 [3,1,0,6,0,7,8,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step340998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340999⟩, True.intro⟩, step341000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160411 : Forces 13 101 11 [3,1,0,6,0,7,8,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step244961
  decide +kernel

theorem step95768 : Forces 13 101 10 [3,1,0,6,0,7,8,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step160407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160408⟩, True.intro⟩, step160409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160410⟩, step160411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46670 : Forces 13 101 9 [3,1,0,6,0,7,8,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step95763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95764⟩, True.intro⟩, step95765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95766⟩, step95767⟩, step95768⟩, True.intro⟩
  decide +kernel

theorem step46671 : Forces 13 101 9 [3,1,0,6,0,7,0,5,8,0,0,2] [] Required := by
  refine priced 10000 [(133,p 0x659314918a41524e622394834618830c2),(667,p 0x659314918a41524e62239482c518828c2),(400,p 0x659294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step95769 : Forces 13 101 10 [3,1,0,6,0,7,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95770 : Forces 13 101 10 [3,1,9,6,0,7,0,5,0,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step95771 : Forces 13 101 10 [3,1,0,6,9,7,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step160412 : Forces 13 101 11 [3,1,0,6,0,7,9,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160413 : Forces 13 101 11 [3,1,10,6,0,7,9,5,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step160414 : Forces 13 101 11 [3,1,0,6,10,7,9,5,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step160415 : Forces 13 101 11 [3,1,0,6,0,7,9,5,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step244962 : Forces 13 101 12 [3,1,0,6,0,7,9,5,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step244963 : Forces 13 101 12 [3,1,11,6,0,7,9,5,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step244964 : Forces 13 101 12 [3,1,0,6,11,7,9,5,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step244965 : Forces 13 101 12 [3,1,0,6,0,7,9,5,11,8,10,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step160416 : Forces 13 101 11 [3,1,0,6,0,7,9,5,0,8,10,2] [] Required := by
  refine splitGap ?_ step244962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244963⟩, True.intro⟩, step244964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95772 : Forces 13 101 10 [3,1,0,6,0,7,9,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step160412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160413⟩, True.intro⟩, step160414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160415⟩, True.intro⟩, step160416⟩, True.intro⟩
  decide +kernel

theorem step95773 : Forces 13 101 10 [3,1,0,6,0,7,0,5,9,8,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step160417 : Forces 13 101 11 [3,1,0,6,0,7,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160418 : Forces 13 101 11 [3,1,10,6,0,7,0,5,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160419 : Forces 13 101 11 [3,1,0,6,10,7,0,5,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160420 : Forces 13 101 11 [3,1,0,6,0,7,10,5,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step160421 : Forces 13 101 11 [3,1,0,6,0,7,0,5,10,8,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834618828c2),(1,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step95774 : Forces 13 101 10 [3,1,0,6,0,7,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step160417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160418⟩, True.intro⟩, step160419⟩, True.intro⟩, step160420⟩, True.intro⟩, step160421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46672 : Forces 13 101 9 [3,1,0,6,0,7,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step95769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95770⟩, True.intro⟩, step95771⟩, True.intro⟩, step95772⟩, True.intro⟩, step95773⟩, True.intro⟩, step95774⟩, True.intro⟩
  decide +kernel

theorem step95775 : Forces 13 101 10 [3,1,0,6,0,7,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95776 : Forces 13 101 10 [3,1,9,6,0,7,0,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95777 : Forces 13 101 10 [3,1,0,6,9,7,0,5,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step244966 : Forces 13 101 12 [3,1,0,6,0,7,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244967 : Forces 13 101 12 [3,1,11,6,0,7,9,5,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step244968 : Forces 13 101 12 [3,1,0,6,11,7,9,5,0,0,8,2] [] Required := by
  refine priced 9997 [(278,p 0x659312816938a4984a4a34618830c2),(555,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step244969 : Forces 13 101 12 [3,1,0,6,0,7,9,5,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244970 : Forces 13 101 12 [3,1,0,6,0,7,9,5,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step160422 : Forces 13 101 11 [3,1,0,6,0,7,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step244966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244967⟩, True.intro⟩, step244968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244969⟩, step244970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95778 : Forces 13 101 10 [3,1,0,6,0,7,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160422
  decide +kernel

theorem step244971 : Forces 13 101 12 [3,1,0,6,0,7,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step244972 : Forces 13 101 12 [3,1,11,6,0,7,0,5,9,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step244973 : Forces 13 101 12 [3,1,0,6,11,7,0,5,9,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step341002 : Forces 13 101 13 [3,1,0,6,0,7,11,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341003 : Forces 13 101 13 [3,1,12,6,0,7,11,5,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step341004 : Forces 13 101 13 [3,1,0,6,12,7,11,5,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step341005 : Forces 13 101 13 [3,1,0,6,0,7,11,5,9,12,8,2] [] Required := by
  refine priced 10002 [(441,p 0x26394834618820c2),(834,p 0x1e314824418820c2),(49,p 0x1e31481c318818c2),(147,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step244974 : Forces 13 101 12 [3,1,0,6,0,7,11,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step341002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341003⟩, True.intro⟩, step341004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244975 : Forces 13 101 12 [3,1,0,6,0,7,0,5,9,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step160423 : Forces 13 101 11 [3,1,0,6,0,7,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step244971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244972⟩, True.intro⟩, step244973⟩, True.intro⟩, step244974⟩, True.intro⟩, True.intro⟩, step244975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95779 : Forces 13 101 10 [3,1,0,6,0,7,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160423
  decide +kernel

theorem step244976 : Forces 13 101 12 [3,1,0,6,0,7,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step244977 : Forces 13 101 12 [3,1,11,6,0,7,0,5,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step244978 : Forces 13 101 12 [3,1,0,6,11,7,0,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step341006 : Forces 13 101 13 [3,1,0,6,0,7,11,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341007 : Forces 13 101 13 [3,1,12,6,0,7,11,5,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step341008 : Forces 13 101 13 [3,1,0,6,12,7,11,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step341009 : Forces 13 101 13 [3,1,0,6,0,7,11,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step244979 : Forces 13 101 12 [3,1,0,6,0,7,11,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step341006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341007⟩, True.intro⟩, step341008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341010 : Forces 13 101 13 [3,1,0,6,0,7,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341011 : Forces 13 101 13 [3,1,12,6,0,7,0,5,11,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step341012 : Forces 13 101 13 [3,1,0,6,12,7,0,5,11,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step341013 : Forces 13 101 13 [3,1,0,6,0,7,12,5,11,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step244980 : Forces 13 101 12 [3,1,0,6,0,7,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step341010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341011⟩, True.intro⟩, step341012⟩, True.intro⟩, step341013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160424 : Forces 13 101 11 [3,1,0,6,0,7,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step244976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244977⟩, True.intro⟩, step244978⟩, True.intro⟩, step244979⟩, True.intro⟩, step244980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95780 : Forces 13 101 10 [3,1,0,6,0,7,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160424
  decide +kernel

theorem step46673 : Forces 13 101 9 [3,1,0,6,0,7,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step95775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95776⟩, True.intro⟩, step95777⟩, True.intro⟩, step95778⟩, True.intro⟩, step95779⟩, step95780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20406 : Forces 13 101 8 [3,1,0,6,0,7,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46668⟩, True.intro⟩, step46669⟩, True.intro⟩, step46670⟩, True.intro⟩, step46671⟩, step46672⟩, step46673⟩, True.intro⟩
  decide +kernel

end Pure13L101
