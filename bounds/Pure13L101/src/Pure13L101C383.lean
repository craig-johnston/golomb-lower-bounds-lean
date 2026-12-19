import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27309 : Forces 13 101 9 [1,4,0,0,0,0,2,0,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27310 : Forces 13 101 9 [1,4,8,0,0,0,2,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step111487 : Forces 13 101 11 [1,4,0,8,0,0,2,0,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111488 : Forces 13 101 11 [1,4,10,8,0,0,2,0,0,7,6,3] [] Required := by
  refine priced 5 [(1,p 0x174c841c79a2948),(1,p 0x1344841c7962948)] ?_
  decide +kernel

theorem step178942 : Forces 13 101 12 [1,4,0,8,10,0,2,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178943 : Forces 13 101 12 [1,4,11,8,10,0,2,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step178944 : Forces 13 101 12 [1,4,0,8,10,11,2,0,0,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step178945 : Forces 13 101 12 [1,4,0,8,10,0,2,11,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step178946 : Forces 13 101 12 [1,4,0,8,10,0,2,0,11,7,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step111489 : Forces 13 101 11 [1,4,0,8,10,0,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step178942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178943⟩, True.intro⟩, True.intro⟩, step178944⟩, True.intro⟩, step178945⟩, step178946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178947 : Forces 13 101 12 [1,4,0,8,0,10,2,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step178948 : Forces 13 101 12 [1,4,11,8,0,10,2,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step407680 : Forces 13 101 15 [1,4,0,8,11,10,2,0,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step407681 : Forces 13 101 15 [1,4,14,8,11,10,2,0,0,7,6,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step407682 : Forces 13 101 15 [1,4,0,8,11,10,2,14,0,7,6,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step407683 : Forces 13 101 15 [1,4,0,8,11,10,2,0,14,7,6,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step356623 : Forces 13 101 14 [1,4,0,8,11,10,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step407680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407682⟩, step407683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266916 : Forces 13 101 13 [1,4,0,8,11,10,2,0,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step356623
  decide +kernel

theorem step178949 : Forces 13 101 12 [1,4,0,8,11,10,2,0,0,7,6,3] [] Required := by
  refine advance 5 7 ?_ step266916
  decide +kernel

theorem step178950 : Forces 13 101 12 [1,4,0,8,0,10,2,11,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step407684 : Forces 13 101 15 [1,4,0,8,0,10,2,0,11,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step407685 : Forces 13 101 15 [1,4,14,8,0,10,2,0,11,7,6,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step407686 : Forces 13 101 15 [1,4,0,8,14,10,2,0,11,7,6,3] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step407687 : Forces 13 101 15 [1,4,0,8,0,10,2,14,11,7,6,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step356624 : Forces 13 101 14 [1,4,0,8,0,10,2,0,11,7,6,3] [] Required := by
  refine splitGap ?_ step407684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407685⟩, True.intro⟩, step407686⟩, True.intro⟩, True.intro⟩, step407687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266917 : Forces 13 101 13 [1,4,0,8,0,10,2,0,11,7,6,3] [] Required := by
  refine advance 9 11 ?_ step356624
  decide +kernel

theorem step178951 : Forces 13 101 12 [1,4,0,8,0,10,2,0,11,7,6,3] [] Required := by
  refine advance 5 7 ?_ step266917
  decide +kernel

theorem step111490 : Forces 13 101 11 [1,4,0,8,0,10,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step178947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178948⟩, True.intro⟩, step178949⟩, True.intro⟩, True.intro⟩, step178950⟩, step178951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178952 : Forces 13 101 12 [1,4,0,8,0,0,2,10,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step178953 : Forces 13 101 12 [1,4,11,8,0,0,2,10,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step407688 : Forces 13 101 15 [1,4,0,8,11,0,2,10,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407689 : Forces 13 101 15 [1,4,14,8,11,0,2,10,0,7,6,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step407690 : Forces 13 101 15 [1,4,0,8,11,14,2,10,0,7,6,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407691 : Forces 13 101 15 [1,4,0,8,11,0,2,10,14,7,6,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step356625 : Forces 13 101 14 [1,4,0,8,11,0,2,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step407688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407689⟩, True.intro⟩, True.intro⟩, step407690⟩, True.intro⟩, True.intro⟩, step407691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266918 : Forces 13 101 13 [1,4,0,8,11,0,2,10,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step356625
  decide +kernel

theorem step178954 : Forces 13 101 12 [1,4,0,8,11,0,2,10,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step266918
  decide +kernel

theorem step178955 : Forces 13 101 12 [1,4,0,8,0,11,2,10,0,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step178956 : Forces 13 101 12 [1,4,0,8,0,0,2,10,11,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111491 : Forces 13 101 11 [1,4,0,8,0,0,2,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step178952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178953⟩, True.intro⟩, step178954⟩, step178955⟩, True.intro⟩, True.intro⟩, step178956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178957 : Forces 13 101 12 [1,4,0,8,0,0,2,0,10,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step178958 : Forces 13 101 12 [1,4,11,8,0,0,2,0,10,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step266919 : Forces 13 101 13 [1,4,0,8,11,0,2,0,10,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266920 : Forces 13 101 13 [1,4,12,8,11,0,2,0,10,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step266921 : Forces 13 101 13 [1,4,0,8,11,12,2,0,10,7,6,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step266922 : Forces 13 101 13 [1,4,0,8,11,0,2,12,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step178959 : Forces 13 101 12 [1,4,0,8,11,0,2,0,10,7,6,3] [] Required := by
  refine splitGap ?_ step266919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266920⟩, True.intro⟩, True.intro⟩, step266921⟩, True.intro⟩, step266922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178960 : Forces 13 101 12 [1,4,0,8,0,11,2,0,10,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step178961 : Forces 13 101 12 [1,4,0,8,0,0,2,11,10,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step111492 : Forces 13 101 11 [1,4,0,8,0,0,2,0,10,7,6,3] [] Required := by
  refine splitGap ?_ step178957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178958⟩, True.intro⟩, step178959⟩, step178960⟩, True.intro⟩, step178961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59051 : Forces 13 101 10 [1,4,0,8,0,0,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step111487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111488⟩, True.intro⟩, step111489⟩, step111490⟩, True.intro⟩, step111491⟩, step111492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27311 : Forces 13 101 9 [1,4,0,8,0,0,2,0,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step59051
  decide +kernel

theorem step111493 : Forces 13 101 11 [1,4,0,0,8,0,2,0,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111494 : Forces 13 101 11 [1,4,10,0,8,0,2,0,0,7,6,3] [] Required := by
  refine priced 8 [(1,p 0xca64a0e3c731458a41842082102),(2,p 0x2689083873182108)] ?_
  decide +kernel

theorem step178962 : Forces 13 101 12 [1,4,0,10,8,0,2,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178963 : Forces 13 101 12 [1,4,11,10,8,0,2,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step178964 : Forces 13 101 12 [1,4,0,10,8,11,2,0,0,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step178965 : Forces 13 101 12 [1,4,0,10,8,0,2,11,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step178966 : Forces 13 101 12 [1,4,0,10,8,0,2,0,11,7,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step111495 : Forces 13 101 11 [1,4,0,10,8,0,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step178962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178963⟩, True.intro⟩, True.intro⟩, step178964⟩, True.intro⟩, step178965⟩, step178966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111496 : Forces 13 101 11 [1,4,0,0,8,10,2,0,0,7,6,3] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step178967 : Forces 13 101 12 [1,4,0,0,8,0,2,10,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178968 : Forces 13 101 12 [1,4,11,0,8,0,2,10,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step407692 : Forces 13 101 15 [1,4,0,11,8,0,2,10,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407693 : Forces 13 101 15 [1,4,14,11,8,0,2,10,0,7,6,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step407694 : Forces 13 101 15 [1,4,0,11,8,14,2,10,0,7,6,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407695 : Forces 13 101 15 [1,4,0,11,8,0,2,10,14,7,6,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step356626 : Forces 13 101 14 [1,4,0,11,8,0,2,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step407692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407693⟩, True.intro⟩, True.intro⟩, step407694⟩, True.intro⟩, True.intro⟩, step407695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266923 : Forces 13 101 13 [1,4,0,11,8,0,2,10,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step356626
  decide +kernel

theorem step178969 : Forces 13 101 12 [1,4,0,11,8,0,2,10,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step266923
  decide +kernel

theorem step178970 : Forces 13 101 12 [1,4,0,0,8,11,2,10,0,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step178971 : Forces 13 101 12 [1,4,0,0,8,0,2,10,11,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111497 : Forces 13 101 11 [1,4,0,0,8,0,2,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step178967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178968⟩, step178969⟩, True.intro⟩, step178970⟩, True.intro⟩, True.intro⟩, step178971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178972 : Forces 13 101 12 [1,4,0,0,8,0,2,0,10,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178973 : Forces 13 101 12 [1,4,11,0,8,0,2,0,10,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step266924 : Forces 13 101 13 [1,4,0,11,8,0,2,0,10,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266925 : Forces 13 101 13 [1,4,12,11,8,0,2,0,10,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step266926 : Forces 13 101 13 [1,4,0,11,8,12,2,0,10,7,6,3] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step266927 : Forces 13 101 13 [1,4,0,11,8,0,2,12,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step178974 : Forces 13 101 12 [1,4,0,11,8,0,2,0,10,7,6,3] [] Required := by
  refine splitGap ?_ step266924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266925⟩, True.intro⟩, True.intro⟩, step266926⟩, True.intro⟩, step266927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178975 : Forces 13 101 12 [1,4,0,0,8,11,2,0,10,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step178976 : Forces 13 101 12 [1,4,0,0,8,0,2,11,10,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step111498 : Forces 13 101 11 [1,4,0,0,8,0,2,0,10,7,6,3] [] Required := by
  refine splitGap ?_ step178972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178973⟩, step178974⟩, True.intro⟩, step178975⟩, True.intro⟩, step178976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59052 : Forces 13 101 10 [1,4,0,0,8,0,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step111493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111494⟩, step111495⟩, True.intro⟩, step111496⟩, True.intro⟩, step111497⟩, step111498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27312 : Forces 13 101 9 [1,4,0,0,8,0,2,0,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step59052
  decide +kernel

theorem step178977 : Forces 13 101 12 [1,4,0,0,0,8,2,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step178978 : Forces 13 101 12 [1,4,11,0,0,8,2,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step266928 : Forces 13 101 13 [1,4,0,11,0,8,2,0,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step266929 : Forces 13 101 13 [1,4,12,11,0,8,2,0,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step266930 : Forces 13 101 13 [1,4,0,11,12,8,2,0,0,7,6,3] [] Required := by
  refine priced 10000 [(3333,p 0x1544841c420c1c318818c2),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step266931 : Forces 13 101 13 [1,4,0,11,0,8,2,12,0,7,6,3] [] Required := by
  refine priced 4 [(1,p 0xa4a4314a1c318818c2),(1,p 0x12948629418c6),(1,p 0x4a52)] ?_
  decide +kernel

theorem step407696 : Forces 13 101 15 [1,4,0,11,0,8,2,0,12,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step407697 : Forces 13 101 15 [1,4,14,11,0,8,2,0,12,7,6,3] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step407698 : Forces 13 101 15 [1,4,0,11,14,8,2,0,12,7,6,3] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step407699 : Forces 13 101 15 [1,4,0,11,0,8,2,14,12,7,6,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step356627 : Forces 13 101 14 [1,4,0,11,0,8,2,0,12,7,6,3] [] Required := by
  refine splitGap ?_ step407696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407697⟩, True.intro⟩, step407698⟩, True.intro⟩, True.intro⟩, step407699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266932 : Forces 13 101 13 [1,4,0,11,0,8,2,0,12,7,6,3] [] Required := by
  refine advance 9 11 ?_ step356627
  decide +kernel

theorem step178979 : Forces 13 101 12 [1,4,0,11,0,8,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step266928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266929⟩, True.intro⟩, step266930⟩, True.intro⟩, True.intro⟩, step266931⟩, step266932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178980 : Forces 13 101 12 [1,4,0,0,11,8,2,0,0,7,6,3] [] Required := by
  refine priced 3 [(1,p 0x551210710830b1c318818c2)] ?_
  decide +kernel

theorem step178981 : Forces 13 101 12 [1,4,0,0,0,8,2,11,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step178982 : Forces 13 101 12 [1,4,0,0,0,8,2,0,11,7,6,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step111499 : Forces 13 101 11 [1,4,0,0,0,8,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step178977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178978⟩, step178979⟩, step178980⟩, True.intro⟩, True.intro⟩, step178981⟩, step178982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59053 : Forces 13 101 10 [1,4,0,0,0,8,2,0,0,7,6,3] [] Required := by
  refine advance 5 7 ?_ step111499
  decide +kernel

theorem step27313 : Forces 13 101 9 [1,4,0,0,0,8,2,0,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step59053
  decide +kernel

theorem step27314 : Forces 13 101 9 [1,4,0,0,0,0,2,8,0,7,6,3] [] Required := by
  refine priced 16 [(1,p 0x1931281893934512c518828c2),(2,p 0x12948f2c91c318818c2),(1,p 0x25291e59218c6),(2,p 0x162108)] ?_
  decide +kernel

theorem step27315 : Forces 13 101 9 [1,4,0,0,0,0,2,0,8,7,6,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12454 : Forces 13 101 8 [1,4,0,0,0,0,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step27309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27310⟩, step27311⟩, step27312⟩, step27313⟩, True.intro⟩, step27314⟩, step27315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2108 : Forces 13 101 6 [1,0,4,0,0,0,2,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f1483162882),(1,p 0x32cb299283913cd1083122082),(1,p 0xcb29a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step2109 : Forces 13 101 6 [1,5,4,0,0,0,2,0,0,0,0,3] [] Required := by
  refine priced 10000 [(667,p 0x1965954a41c8a258a41852082902),(666,p 0x196574c941c89e58a41842082102),(667,p 0x1955344841c7962108),(667,p 0x65525291e294a)] ?_
  decide +kernel

theorem step2110 : Forces 13 101 6 [1,0,4,5,0,0,2,0,0,0,0,3] [] Required := by
  refine priced 10001 [(143,p 0x1965964c41caa241481ca3162882),(143,p 0x196595ca41c9a239481ca3162882),(71,p 0x1965954941c9a239481ca3162882),(143,p 0x1965954941c89e39481ca3162882),(500,p 0x196594c941c89e314814a3122082),(500,p 0xcb2aa64a0e44b14a4122082),(357,p 0x2e5294)] ?_
  decide +kernel

theorem step5550 : Forces 13 101 7 [1,0,4,0,5,0,2,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step27316 : Forces 13 101 9 [1,6,4,0,5,0,2,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step27317 : Forces 13 101 9 [1,6,4,8,5,0,2,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step27318 : Forces 13 101 9 [1,6,4,0,5,8,2,0,0,0,0,3] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step27319 : Forces 13 101 9 [1,6,4,0,5,0,2,8,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step59054 : Forces 13 101 10 [1,6,4,0,5,0,2,0,8,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step59055 : Forces 13 101 10 [1,6,4,9,5,0,2,0,8,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step59056 : Forces 13 101 10 [1,6,4,0,5,9,2,0,8,0,0,3] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step59057 : Forces 13 101 10 [1,6,4,0,5,0,2,9,8,0,0,3] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step59058 : Forces 13 101 10 [1,6,4,0,5,0,2,0,8,9,0,3] [] Required := by
  refine priced 20 [(2,p 0x3262d431692a520e4c831478a41852082902),(1,p 0x62d644841c398c),(6,p 0x5ad6)] ?_
  decide +kernel

theorem step356628 : Forces 13 101 14 [1,6,4,0,5,0,2,0,8,0,9,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step356629 : Forces 13 101 14 [1,6,4,13,5,0,2,0,8,0,9,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step356630 : Forces 13 101 14 [1,6,4,0,5,13,2,0,8,0,9,3] [] Required := by
  refine priced 9998 [(833,p 0xc98a495290712830941478e41852082902),(834,p 0x294a22420e)] ?_
  decide +kernel

theorem step356631 : Forces 13 101 14 [1,6,4,0,5,0,2,13,8,0,9,3] [] Required := by
  refine priced 20 [(2,p 0xc98a48a520528e4c831478a41852082902),(1,p 0xa528398c)] ?_
  decide +kernel

theorem step407700 : Forces 13 101 15 [1,6,4,0,5,0,2,0,8,13,9,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407701 : Forces 13 101 15 [1,6,4,14,5,0,2,0,8,13,9,3] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step407702 : Forces 13 101 15 [1,6,4,0,5,14,2,0,8,13,9,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step407703 : Forces 13 101 15 [1,6,4,0,5,0,2,14,8,13,9,3] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step356632 : Forces 13 101 14 [1,6,4,0,5,0,2,0,8,13,9,3] [] Required := by
  refine splitGap ?_ step407700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407701⟩, True.intro⟩, step407702⟩, True.intro⟩, step407703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266933 : Forces 13 101 13 [1,6,4,0,5,0,2,0,8,0,9,3] [] Required := by
  refine splitGap ?_ step356628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356629⟩, True.intro⟩, step356630⟩, True.intro⟩, step356631⟩, True.intro⟩, step356632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178983 : Forces 13 101 12 [1,6,4,0,5,0,2,0,8,0,9,3] [] Required := by
  refine advance 10 12 ?_ step266933
  decide +kernel

theorem step111500 : Forces 13 101 11 [1,6,4,0,5,0,2,0,8,0,9,3] [] Required := by
  refine advance 0 3 ?_ step178983
  decide +kernel

theorem step59059 : Forces 13 101 10 [1,6,4,0,5,0,2,0,8,0,9,3] [] Required := by
  refine advance 1 3 ?_ step111500
  decide +kernel

theorem step27320 : Forces 13 101 9 [1,6,4,0,5,0,2,0,8,0,0,3] [] Required := by
  refine splitGap ?_ step59054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59055⟩, True.intro⟩, step59056⟩, True.intro⟩, step59057⟩, True.intro⟩, step59058⟩, step59059⟩, True.intro⟩
  decide +kernel

theorem step27321 : Forces 13 101 9 [1,6,4,0,5,0,2,0,0,8,0,3] [] Required := by
  refine priced 10001 [(1000,p 0x64c5a8caa520e44831458a41852082902),(667,p 0x19316a2a890838f1cc5162106),(333,p 0x3262d455121071e398a)] ?_
  decide +kernel

theorem step27322 : Forces 13 101 9 [1,6,4,0,5,0,2,0,0,0,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12455 : Forces 13 101 8 [1,6,4,0,5,0,2,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step27316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27317⟩, True.intro⟩, step27318⟩, True.intro⟩, step27319⟩, step27320⟩, step27321⟩, step27322⟩, True.intro⟩
  decide +kernel

theorem step5551 : Forces 13 101 7 [1,6,4,0,5,0,2,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step12455
  decide +kernel

theorem step5552 : Forces 13 101 7 [1,0,4,6,5,0,2,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step5553 : Forces 13 101 7 [1,0,4,0,5,6,2,0,0,0,0,3] [] Required := by
  refine priced 20 [(1,p 0xcb2cb2620e2d061482911c831e3882),(1,p 0x32aaa890838b10830e1882),(1,p 0x65525290e1882)] ?_
  decide +kernel

theorem step5554 : Forces 13 101 7 [1,0,4,0,5,0,2,6,0,0,0,3] [] Required := by
  refine priced 5001 [(345,p 0xcb2c96940a49c890628d1483162882),(43,p 0xcb2b94940949c890628b1483162882),(388,p 0xcb2a92940949c890628b14830e1882),(86,p 0x65525290e1882)] ?_
  decide +kernel

theorem step12456 : Forces 13 101 8 [1,0,4,0,5,0,2,0,6,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step59060 : Forces 13 101 10 [1,7,4,0,5,0,2,0,6,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step59061 : Forces 13 101 10 [1,7,4,9,5,0,2,0,6,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step59062 : Forces 13 101 10 [1,7,4,0,5,9,2,0,6,0,0,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step59063 : Forces 13 101 10 [1,7,4,0,5,0,2,9,6,0,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step59064 : Forces 13 101 10 [1,7,4,0,5,0,2,0,6,9,0,3] [] Required := by
  refine priced 10002 [(86,p 0x3262d431692a520e4c831478a41852082902),(431,p 0x3262d431692a520e44731478a41852082902),(690,p 0x3262d431692a520e44731458a41842082102),(690,p 0x19316a22420e3c73142108)] ?_
  decide +kernel

theorem step59065 : Forces 13 101 10 [1,7,4,0,5,0,2,0,6,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27323 : Forces 13 101 9 [1,7,4,0,5,0,2,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step59060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59061⟩, True.intro⟩, step59062⟩, True.intro⟩, step59063⟩, True.intro⟩, step59064⟩, step59065⟩, True.intro⟩
  decide +kernel

theorem step12457 : Forces 13 101 8 [1,7,4,0,5,0,2,0,6,0,0,3] [] Required := by
  refine advance 0 2 ?_ step27323
  decide +kernel

theorem step12458 : Forces 13 101 8 [1,0,4,7,5,0,2,0,6,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step12459 : Forces 13 101 8 [1,0,4,0,5,7,2,0,6,0,0,3] [] Required := by
  refine priced 10005 [(227,p 0x659314932620e31061482911c831e3882),(228,p 0x65931492a520e250612828f1c831e3882),(681,p 0x32c98a493250710830b10830e1882),(455,p 0x32529410840e1882)] ?_
  decide +kernel

theorem step12460 : Forces 13 101 8 [1,0,4,0,5,0,2,7,6,0,0,3] [] Required := by
  refine priced 50 [(1,p 0x659314918a40c51c992628f1483162882),(4,p 0x32c98a48c520990628f1483162882),(2,p 0x3252941cc60e1882)] ?_
  decide +kernel

theorem step12461 : Forces 13 101 8 [1,0,4,0,5,0,2,0,6,7,0,3] [] Required := by
  refine priced 10002 [(196,p 0x64c5a862d264c41cb94628f1c831e3882),(370,p 0x64c5a862d254a41c88e628d1483122082),(316,p 0x64c5a862d254a41c78e628b1483122082),(371,p 0x64c5a862d24c941c78e628b1083122082),(174,p 0x64c5a862d24c941c78e628b10830e1882),(153,p 0xc96b50f1cc50e1882)] ?_
  decide +kernel

theorem step27324 : Forces 13 101 9 [1,0,4,0,5,0,2,0,6,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step178984 : Forces 13 101 12 [1,8,4,0,5,0,2,0,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178985 : Forces 13 101 12 [1,8,4,11,5,0,2,0,6,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step178986 : Forces 13 101 12 [1,8,4,0,5,11,2,0,6,0,7,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step178987 : Forces 13 101 12 [1,8,4,0,5,0,2,11,6,0,7,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step178988 : Forces 13 101 12 [1,8,4,0,5,0,2,0,6,11,7,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111501 : Forces 13 101 11 [1,8,4,0,5,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step178984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178985⟩, True.intro⟩, step178986⟩, True.intro⟩, step178987⟩, True.intro⟩, step178988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59066 : Forces 13 101 10 [1,8,4,0,5,0,2,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111501
  decide +kernel

theorem step27325 : Forces 13 101 9 [1,8,4,0,5,0,2,0,6,0,7,3] [] Required := by
  refine advance 0 2 ?_ step59066
  decide +kernel

theorem step27326 : Forces 13 101 9 [1,0,4,8,5,0,2,0,6,0,7,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step27327 : Forces 13 101 9 [1,0,4,0,5,8,2,0,6,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step27328 : Forces 13 101 9 [1,0,4,0,5,0,2,8,6,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step27329 : Forces 13 101 9 [1,0,4,0,5,0,2,0,6,8,7,3] [] Required := by
  refine priced 10000 [(312,p 0x64b41c992628f1c83162882),(313,p 0x5ca41c992628f1c83162882),(625,p 0x4c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step12462 : Forces 13 101 8 [1,0,4,0,5,0,2,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step27324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27325⟩, True.intro⟩, step27326⟩, True.intro⟩, step27327⟩, True.intro⟩, step27328⟩, True.intro⟩, step27329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5555 : Forces 13 101 7 [1,0,4,0,5,0,2,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step12456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12457⟩, True.intro⟩, step12458⟩, True.intro⟩, step12459⟩, True.intro⟩, step12460⟩, True.intro⟩, step12461⟩, step12462⟩, True.intro⟩
  decide +kernel

theorem step5556 : Forces 13 101 7 [1,0,4,0,5,0,2,0,0,6,0,3] [] Required := by
  refine priced 10002 [(222,p 0xc98b51964c41c990628f1c83162882),(334,p 0xc98b51954a41c890628b1483162882),(333,p 0xc98b51954a41c890628b1483122082),(889,p 0xc98b51544841c78e628b10830e1882)] ?_
  decide +kernel

theorem step12463 : Forces 13 101 8 [1,0,4,0,5,0,2,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step111502 : Forces 13 101 11 [1,7,4,0,5,0,2,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111503 : Forces 13 101 11 [1,7,4,10,5,0,2,0,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step111504 : Forces 13 101 11 [1,7,4,0,5,10,2,0,0,0,6,3] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step111505 : Forces 13 101 11 [1,7,4,0,5,0,2,10,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step356633 : Forces 13 101 14 [1,7,4,0,5,0,2,0,10,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step356634 : Forces 13 101 14 [1,7,4,13,5,0,2,0,10,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step407704 : Forces 13 101 15 [1,7,4,0,5,13,2,0,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407705 : Forces 13 101 15 [1,7,4,14,5,13,2,0,10,0,6,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step407706 : Forces 13 101 15 [1,7,4,0,5,13,2,14,10,0,6,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step407707 : Forces 13 101 15 [1,7,4,0,5,13,2,0,10,14,6,3] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step356635 : Forces 13 101 14 [1,7,4,0,5,13,2,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step407704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407706⟩, True.intro⟩, step407707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407708 : Forces 13 101 15 [1,7,4,0,5,0,2,13,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407709 : Forces 13 101 15 [1,7,4,14,5,0,2,13,10,0,6,3] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step407710 : Forces 13 101 15 [1,7,4,0,5,14,2,13,10,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x64a52458a41842082102),(3333,p 0x5294)] ?_
  decide +kernel

theorem step407711 : Forces 13 101 15 [1,7,4,0,5,0,2,13,10,14,6,3] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step356636 : Forces 13 101 14 [1,7,4,0,5,0,2,13,10,0,6,3] [] Required := by
  refine splitGap ?_ step407708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407709⟩, True.intro⟩, step407710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407712 : Forces 13 101 15 [1,7,4,0,5,0,2,0,10,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407713 : Forces 13 101 15 [1,7,4,14,5,0,2,0,10,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step407714 : Forces 13 101 15 [1,7,4,0,5,14,2,0,10,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step433689 : Forces 13 101 16 [1,7,4,0,5,0,2,14,10,13,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433690 : Forces 13 101 16 [1,7,4,15,5,0,2,14,10,13,6,3] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step433691 : Forces 13 101 16 [1,7,4,0,5,15,2,14,10,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step407715 : Forces 13 101 15 [1,7,4,0,5,0,2,14,10,13,6,3] [] Required := by
  refine splitGap ?_ step433689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433690⟩, True.intro⟩, step433691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356637 : Forces 13 101 14 [1,7,4,0,5,0,2,0,10,13,6,3] [] Required := by
  refine splitGap ?_ step407712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407713⟩, True.intro⟩, step407714⟩, True.intro⟩, step407715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266934 : Forces 13 101 13 [1,7,4,0,5,0,2,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step356633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356634⟩, True.intro⟩, step356635⟩, True.intro⟩, step356636⟩, True.intro⟩, step356637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178989 : Forces 13 101 12 [1,7,4,0,5,0,2,0,10,0,6,3] [] Required := by
  refine advance 0 3 ?_ step266934
  decide +kernel

theorem step111506 : Forces 13 101 11 [1,7,4,0,5,0,2,0,10,0,6,3] [] Required := by
  refine advance 1 3 ?_ step178989
  decide +kernel

theorem step111507 : Forces 13 101 11 [1,7,4,0,5,0,2,0,0,10,6,3] [] Required := by
  refine priced 8 [(1,p 0xca64a0e3c731458a41842082102),(2,p 0x2689083873182108)] ?_
  decide +kernel

theorem step59067 : Forces 13 101 10 [1,7,4,0,5,0,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step111502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111503⟩, True.intro⟩, step111504⟩, True.intro⟩, step111505⟩, step111506⟩, step111507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27330 : Forces 13 101 9 [1,7,4,0,5,0,2,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59067
  decide +kernel

theorem step12464 : Forces 13 101 8 [1,7,4,0,5,0,2,0,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step27330
  decide +kernel

theorem step12465 : Forces 13 101 8 [1,0,4,7,5,0,2,0,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step12466 : Forces 13 101 8 [1,0,4,0,5,7,2,0,0,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12467 : Forces 13 101 8 [1,0,4,0,5,0,2,7,0,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step27331 : Forces 13 101 9 [1,0,4,0,5,0,2,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step27332 : Forces 13 101 9 [1,8,4,0,5,0,2,0,7,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step27333 : Forces 13 101 9 [1,0,4,8,5,0,2,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step27334 : Forces 13 101 9 [1,0,4,0,5,8,2,0,7,0,6,3] [] Required := by
  refine priced 10002 [(417,p 0x193149264a0e250610828f1c83162882),(416,p 0xc98a493250710830b10830e1882),(834,p 0xc96a493250710830b10830e1882),(416,p 0xb528890838b10830e1882)] ?_
  decide +kernel

theorem step27335 : Forces 13 101 9 [1,0,4,0,5,0,2,8,7,0,6,3] [] Required := by
  refine priced 10001 [(169,p 0x19314918a40c51cc96629320831e3882),(594,p 0x19314918a40c51c992628f1483162882),(1610,p 0xa1082)] ?_
  decide +kernel

theorem step27336 : Forces 13 101 9 [1,0,4,0,5,0,2,0,7,8,6,3] [] Required := by
  refine priced 10000 [(114,p 0x64c41c990628f1883162882),(454,p 0x64c41c890628f1883162882),(341,p 0x4c841c78e628b14830e1882),(682,p 0x44841c78e628b10830e1882),(341,p 0x44841c398c10840e1882)] ?_
  decide +kernel

theorem step12468 : Forces 13 101 8 [1,0,4,0,5,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step27331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27332⟩, True.intro⟩, step27333⟩, True.intro⟩, step27334⟩, True.intro⟩, step27335⟩, True.intro⟩, step27336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27337 : Forces 13 101 9 [1,0,4,0,5,0,2,0,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step27338 : Forces 13 101 9 [1,8,4,0,5,0,2,0,0,7,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step27339 : Forces 13 101 9 [1,0,4,8,5,0,2,0,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step27340 : Forces 13 101 9 [1,0,4,0,5,8,2,0,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step27341 : Forces 13 101 9 [1,0,4,0,5,0,2,8,0,7,6,3] [] Required := by
  refine priced 9999 [(645,p 0xc98940c49c990628f1c83162882),(323,p 0xa92940949c88e628b14830e1882),(322,p 0x94a478e628b10830e1882),(1129,p 0xa1082)] ?_
  decide +kernel

theorem step27342 : Forces 13 101 9 [1,0,4,0,5,0,2,0,8,7,6,3] [] Required := by
  refine priced 10000 [(114,p 0x64c41c990628f1883162882),(454,p 0x64c41c890628f1883162882),(341,p 0x4c841c78e628b14830e1882),(682,p 0x44841c78e628b10830e1882),(341,p 0x44841c398c10840e1882)] ?_
  decide +kernel

theorem step12469 : Forces 13 101 8 [1,0,4,0,5,0,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step27337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27338⟩, True.intro⟩, step27339⟩, True.intro⟩, step27340⟩, True.intro⟩, step27341⟩, step27342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5557 : Forces 13 101 7 [1,0,4,0,5,0,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step12463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12464⟩, True.intro⟩, step12465⟩, True.intro⟩, step12466⟩, True.intro⟩, step12467⟩, step12468⟩, step12469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2111 : Forces 13 101 6 [1,0,4,0,5,0,2,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step5550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5551⟩, True.intro⟩, step5552⟩, True.intro⟩, step5553⟩, True.intro⟩, step5554⟩, step5555⟩, step5556⟩, step5557⟩, True.intro⟩
  decide +kernel

theorem step2112 : Forces 13 101 6 [1,0,4,0,0,5,2,0,0,0,0,3] [] Required := by
  refine priced 10001 [(385,p 0x196594c941c4a0c44d1883122082),(769,p 0x196594c941c4a0c3cd1483122082),(384,p 0x196554c841c420c3c910830e1882),(385,p 0x1965544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step2113 : Forces 13 101 6 [1,0,4,0,0,0,2,5,0,0,0,3] [] Required := by
  refine priced 6 [(1,p 0x19657292812939144b1483122082)] ?_
  decide +kernel

end Pure13L101
