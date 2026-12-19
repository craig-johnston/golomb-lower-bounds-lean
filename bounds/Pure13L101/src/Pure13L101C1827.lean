import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45410 : Forces 13 101 9 [2,1,0,0,6,0,7,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step45411 : Forces 13 101 9 [2,1,8,0,6,0,7,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156721 : Forces 13 101 11 [2,1,0,8,6,0,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156722 : Forces 13 101 11 [2,1,10,8,6,0,7,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step238532 : Forces 13 101 12 [2,1,0,8,6,10,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238533 : Forces 13 101 12 [2,1,11,8,6,10,7,0,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step333898 : Forces 13 101 13 [2,1,0,8,6,10,7,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333899 : Forces 13 101 13 [2,1,12,8,6,10,7,11,0,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step333900 : Forces 13 101 13 [2,1,0,8,6,10,7,11,12,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step333901 : Forces 13 101 13 [2,1,0,8,6,10,7,11,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238534 : Forces 13 101 12 [2,1,0,8,6,10,7,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step333898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333900⟩, step333901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333902 : Forces 13 101 13 [2,1,0,8,6,10,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333903 : Forces 13 101 13 [2,1,12,8,6,10,7,0,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step333904 : Forces 13 101 13 [2,1,0,8,6,10,7,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step333905 : Forces 13 101 13 [2,1,0,8,6,10,7,0,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238535 : Forces 13 101 12 [2,1,0,8,6,10,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step333902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333904⟩, True.intro⟩, step333905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238536 : Forces 13 101 12 [2,1,0,8,6,10,7,0,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156723 : Forces 13 101 11 [2,1,0,8,6,10,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238534⟩, step238535⟩, step238536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238537 : Forces 13 101 12 [2,1,0,8,6,0,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step238538 : Forces 13 101 12 [2,1,11,8,6,0,7,10,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step238539 : Forces 13 101 12 [2,1,0,8,6,11,7,10,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step333906 : Forces 13 101 13 [2,1,0,8,6,0,7,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333907 : Forces 13 101 13 [2,1,12,8,6,0,7,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step396429 : Forces 13 101 14 [2,1,0,8,6,12,7,10,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396430 : Forces 13 101 14 [2,1,13,8,6,12,7,10,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step396431 : Forces 13 101 14 [2,1,0,8,6,12,7,10,11,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step333908 : Forces 13 101 13 [2,1,0,8,6,12,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step396429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333909 : Forces 13 101 13 [2,1,0,8,6,0,7,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238540 : Forces 13 101 12 [2,1,0,8,6,0,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step333906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333907⟩, True.intro⟩, True.intro⟩, step333908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333910 : Forces 13 101 13 [2,1,0,8,6,0,7,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333911 : Forces 13 101 13 [2,1,12,8,6,0,7,10,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step396432 : Forces 13 101 14 [2,1,0,8,6,12,7,10,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396433 : Forces 13 101 14 [2,1,13,8,6,12,7,10,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396434 : Forces 13 101 14 [2,1,0,8,6,12,7,10,13,11,5,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step333912 : Forces 13 101 13 [2,1,0,8,6,12,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step396432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396435 : Forces 13 101 14 [2,1,0,8,6,0,7,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step396436 : Forces 13 101 14 [2,1,13,8,6,0,7,10,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396437 : Forces 13 101 14 [2,1,0,8,6,13,7,10,12,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step333913 : Forces 13 101 13 [2,1,0,8,6,0,7,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step396435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396436⟩, True.intro⟩, True.intro⟩, step396437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238541 : Forces 13 101 12 [2,1,0,8,6,0,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step333910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333911⟩, True.intro⟩, True.intro⟩, step333912⟩, True.intro⟩, True.intro⟩, step333913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156724 : Forces 13 101 11 [2,1,0,8,6,0,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238538⟩, True.intro⟩, True.intro⟩, step238539⟩, True.intro⟩, True.intro⟩, step238540⟩, step238541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238542 : Forces 13 101 12 [2,1,0,8,6,0,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238543 : Forces 13 101 12 [2,1,11,8,6,0,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step333914 : Forces 13 101 13 [2,1,0,8,6,11,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333915 : Forces 13 101 13 [2,1,12,8,6,11,7,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step396438 : Forces 13 101 14 [2,1,0,8,6,11,7,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396439 : Forces 13 101 14 [2,1,13,8,6,11,7,12,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step396440 : Forces 13 101 14 [2,1,0,8,6,11,7,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step333916 : Forces 13 101 13 [2,1,0,8,6,11,7,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step396438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333917 : Forces 13 101 13 [2,1,0,8,6,11,7,0,10,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238544 : Forces 13 101 12 [2,1,0,8,6,11,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step333914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333916⟩, True.intro⟩, step333917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333918 : Forces 13 101 13 [2,1,0,8,6,0,7,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333919 : Forces 13 101 13 [2,1,12,8,6,0,7,11,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step333920 : Forces 13 101 13 [2,1,0,8,6,12,7,11,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step333921 : Forces 13 101 13 [2,1,0,8,6,0,7,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238545 : Forces 13 101 12 [2,1,0,8,6,0,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step333918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333919⟩, True.intro⟩, True.intro⟩, step333920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333922 : Forces 13 101 13 [2,1,0,8,6,0,7,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333923 : Forces 13 101 13 [2,1,12,8,6,0,7,0,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step333924 : Forces 13 101 13 [2,1,0,8,6,12,7,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step396441 : Forces 13 101 14 [2,1,0,8,6,0,7,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step396442 : Forces 13 101 14 [2,1,13,8,6,0,7,12,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396443 : Forces 13 101 14 [2,1,0,8,6,13,7,12,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step333925 : Forces 13 101 13 [2,1,0,8,6,0,7,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step396441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396442⟩, True.intro⟩, True.intro⟩, step396443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238546 : Forces 13 101 12 [2,1,0,8,6,0,7,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step333922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333923⟩, True.intro⟩, True.intro⟩, step333924⟩, True.intro⟩, step333925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156725 : Forces 13 101 11 [2,1,0,8,6,0,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238543⟩, True.intro⟩, True.intro⟩, step238544⟩, True.intro⟩, step238545⟩, True.intro⟩, step238546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238547 : Forces 13 101 12 [2,1,0,8,6,0,7,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238548 : Forces 13 101 12 [2,1,11,8,6,0,7,0,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step333926 : Forces 13 101 13 [2,1,0,8,6,11,7,0,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step333927 : Forces 13 101 13 [2,1,12,8,6,11,7,0,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step333928 : Forces 13 101 13 [2,1,0,8,6,11,7,12,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step396444 : Forces 13 101 14 [2,1,0,8,6,11,7,0,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396445 : Forces 13 101 14 [2,1,13,8,6,11,7,0,12,10,5,4] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step396446 : Forces 13 101 14 [2,1,0,8,6,11,7,13,12,10,5,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step333929 : Forces 13 101 13 [2,1,0,8,6,11,7,0,12,10,5,4] [] Required := by
  refine splitGap ?_ step396444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238549 : Forces 13 101 12 [2,1,0,8,6,11,7,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step333926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333928⟩, step333929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333930 : Forces 13 101 13 [2,1,0,8,6,0,7,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333931 : Forces 13 101 13 [2,1,12,8,6,0,7,11,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step333932 : Forces 13 101 13 [2,1,0,8,6,12,7,11,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step396447 : Forces 13 101 14 [2,1,0,8,6,0,7,11,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step396448 : Forces 13 101 14 [2,1,13,8,6,0,7,11,12,10,5,4] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step396449 : Forces 13 101 14 [2,1,0,8,6,13,7,11,12,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step333933 : Forces 13 101 13 [2,1,0,8,6,0,7,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step396447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396448⟩, True.intro⟩, True.intro⟩, step396449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238550 : Forces 13 101 12 [2,1,0,8,6,0,7,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step333930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333931⟩, True.intro⟩, True.intro⟩, step333932⟩, True.intro⟩, True.intro⟩, step333933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333934 : Forces 13 101 13 [2,1,0,8,6,0,7,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333935 : Forces 13 101 13 [2,1,12,8,6,0,7,0,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step333936 : Forces 13 101 13 [2,1,0,8,6,12,7,0,11,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step333937 : Forces 13 101 13 [2,1,0,8,6,0,7,12,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238551 : Forces 13 101 12 [2,1,0,8,6,0,7,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step333934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333935⟩, True.intro⟩, True.intro⟩, step333936⟩, True.intro⟩, step333937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156726 : Forces 13 101 11 [2,1,0,8,6,0,7,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step238547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238548⟩, True.intro⟩, True.intro⟩, step238549⟩, True.intro⟩, step238550⟩, step238551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93636 : Forces 13 101 10 [2,1,0,8,6,0,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156722⟩, True.intro⟩, True.intro⟩, step156723⟩, True.intro⟩, step156724⟩, step156725⟩, step156726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45412 : Forces 13 101 9 [2,1,0,8,6,0,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93636
  decide +kernel

theorem step156727 : Forces 13 101 11 [2,1,0,0,6,8,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step156728 : Forces 13 101 11 [2,1,10,0,6,8,7,0,0,0,5,4] [] Required := by
  refine priced 4 [(1,p 0x6534c841c2908),(1,p 0x154c84202908)] ?_
  decide +kernel

theorem step238552 : Forces 13 101 12 [2,1,0,10,6,8,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238553 : Forces 13 101 12 [2,1,11,10,6,8,7,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step333938 : Forces 13 101 13 [2,1,0,10,6,8,7,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333939 : Forces 13 101 13 [2,1,12,10,6,8,7,11,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step396450 : Forces 13 101 14 [2,1,0,10,6,8,7,11,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396451 : Forces 13 101 14 [2,1,13,10,6,8,7,11,12,0,5,4] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step396452 : Forces 13 101 14 [2,1,0,10,6,8,7,11,12,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step333940 : Forces 13 101 13 [2,1,0,10,6,8,7,11,12,0,5,4] [] Required := by
  refine splitGap ?_ step396450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333941 : Forces 13 101 13 [2,1,0,10,6,8,7,11,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238554 : Forces 13 101 12 [2,1,0,10,6,8,7,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step333938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333940⟩, step333941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333942 : Forces 13 101 13 [2,1,0,10,6,8,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333943 : Forces 13 101 13 [2,1,12,10,6,8,7,0,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step396453 : Forces 13 101 14 [2,1,0,10,6,8,7,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396454 : Forces 13 101 14 [2,1,13,10,6,8,7,12,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step396455 : Forces 13 101 14 [2,1,0,10,6,8,7,12,11,13,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step333944 : Forces 13 101 13 [2,1,0,10,6,8,7,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step396453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333945 : Forces 13 101 13 [2,1,0,10,6,8,7,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238555 : Forces 13 101 12 [2,1,0,10,6,8,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step333942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333944⟩, True.intro⟩, step333945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238556 : Forces 13 101 12 [2,1,0,10,6,8,7,0,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156729 : Forces 13 101 11 [2,1,0,10,6,8,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238554⟩, step238555⟩, step238556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238557 : Forces 13 101 12 [2,1,0,0,6,8,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238558 : Forces 13 101 12 [2,1,11,0,6,8,7,10,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step238559 : Forces 13 101 12 [2,1,0,11,6,8,7,10,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step238560 : Forces 13 101 12 [2,1,0,0,6,8,7,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step238561 : Forces 13 101 12 [2,1,0,0,6,8,7,10,0,11,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step156730 : Forces 13 101 11 [2,1,0,0,6,8,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238558⟩, step238559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238560⟩, step238561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238562 : Forces 13 101 12 [2,1,0,0,6,8,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step238563 : Forces 13 101 12 [2,1,11,0,6,8,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step333946 : Forces 13 101 13 [2,1,0,11,6,8,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333947 : Forces 13 101 13 [2,1,12,11,6,8,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step396456 : Forces 13 101 14 [2,1,0,11,6,8,7,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396457 : Forces 13 101 14 [2,1,13,11,6,8,7,12,10,0,5,4] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step396458 : Forces 13 101 14 [2,1,0,11,6,8,7,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step333948 : Forces 13 101 13 [2,1,0,11,6,8,7,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step396456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333949 : Forces 13 101 13 [2,1,0,11,6,8,7,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238564 : Forces 13 101 12 [2,1,0,11,6,8,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step333946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333948⟩, True.intro⟩, step333949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238565 : Forces 13 101 12 [2,1,0,0,6,8,7,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step238566 : Forces 13 101 12 [2,1,0,0,6,8,7,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step156731 : Forces 13 101 11 [2,1,0,0,6,8,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238563⟩, step238564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238565⟩, True.intro⟩, step238566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156732 : Forces 13 101 11 [2,1,0,0,6,8,7,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93637 : Forces 13 101 10 [2,1,0,0,6,8,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156728⟩, step156729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156730⟩, step156731⟩, step156732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45413 : Forces 13 101 9 [2,1,0,0,6,8,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93637
  decide +kernel

theorem step156733 : Forces 13 101 11 [2,1,0,0,6,0,7,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156734 : Forces 13 101 11 [2,1,10,0,6,0,7,8,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step238567 : Forces 13 101 12 [2,1,0,10,6,0,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step238568 : Forces 13 101 12 [2,1,11,10,6,0,7,8,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step333950 : Forces 13 101 13 [2,1,0,10,6,11,7,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333951 : Forces 13 101 13 [2,1,12,10,6,11,7,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step333952 : Forces 13 101 13 [2,1,0,10,6,11,7,8,12,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step333953 : Forces 13 101 13 [2,1,0,10,6,11,7,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238569 : Forces 13 101 12 [2,1,0,10,6,11,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step333950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333952⟩, step333953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333954 : Forces 13 101 13 [2,1,0,10,6,0,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333955 : Forces 13 101 13 [2,1,12,10,6,0,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step333956 : Forces 13 101 13 [2,1,0,10,6,12,7,8,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step333957 : Forces 13 101 13 [2,1,0,10,6,0,7,8,11,12,5,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step238570 : Forces 13 101 12 [2,1,0,10,6,0,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step333954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333955⟩, True.intro⟩, True.intro⟩, step333956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238571 : Forces 13 101 12 [2,1,0,10,6,0,7,8,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156735 : Forces 13 101 11 [2,1,0,10,6,0,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238568⟩, True.intro⟩, True.intro⟩, step238569⟩, True.intro⟩, True.intro⟩, step238570⟩, step238571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238572 : Forces 13 101 12 [2,1,0,0,6,10,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238573 : Forces 13 101 12 [2,1,11,0,6,10,7,8,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step238574 : Forces 13 101 12 [2,1,0,11,6,10,7,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step333958 : Forces 13 101 13 [2,1,0,0,6,10,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step333959 : Forces 13 101 13 [2,1,12,0,6,10,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step333960 : Forces 13 101 13 [2,1,0,12,6,10,7,8,11,0,5,4] [] Required := by
  refine priced 33 [(2,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step333961 : Forces 13 101 13 [2,1,0,0,6,10,7,8,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238575 : Forces 13 101 12 [2,1,0,0,6,10,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step333958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333959⟩, step333960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238576 : Forces 13 101 12 [2,1,0,0,6,10,7,8,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156736 : Forces 13 101 11 [2,1,0,0,6,10,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238573⟩, step238574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238575⟩, step238576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238577 : Forces 13 101 12 [2,1,0,0,6,0,7,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step396459 : Forces 13 101 14 [2,1,11,0,6,0,7,8,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step396460 : Forces 13 101 14 [2,1,11,13,6,0,7,8,10,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step448922 : Forces 13 101 17 [2,1,11,0,6,13,7,8,10,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448923 : Forces 13 101 17 [2,1,11,16,6,13,7,8,10,0,5,4] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step448924 : Forces 13 101 17 [2,1,11,0,6,13,7,8,10,16,5,4] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step443297 : Forces 13 101 16 [2,1,11,0,6,13,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step448922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429245 : Forces 13 101 15 [2,1,11,0,6,13,7,8,10,0,5,4] [] Required := by
  refine advance 6 8 ?_ step443297
  decide +kernel

theorem step396461 : Forces 13 101 14 [2,1,11,0,6,13,7,8,10,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429245
  decide +kernel

theorem step396462 : Forces 13 101 14 [2,1,11,0,6,0,7,8,10,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step333962 : Forces 13 101 13 [2,1,11,0,6,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step396459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396460⟩, True.intro⟩, step396461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238578 : Forces 13 101 12 [2,1,11,0,6,0,7,8,10,0,5,4] [] Required := by
  refine advance 1 3 ?_ step333962
  decide +kernel

theorem step333963 : Forces 13 101 13 [2,1,0,11,6,0,7,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333964 : Forces 13 101 13 [2,1,12,11,6,0,7,8,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step333965 : Forces 13 101 13 [2,1,0,11,6,12,7,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step333966 : Forces 13 101 13 [2,1,0,11,6,0,7,8,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238579 : Forces 13 101 12 [2,1,0,11,6,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step333963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333964⟩, True.intro⟩, True.intro⟩, step333965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238580 : Forces 13 101 12 [2,1,0,0,6,11,7,8,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238581 : Forces 13 101 12 [2,1,0,0,6,0,7,8,10,11,5,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step156737 : Forces 13 101 11 [2,1,0,0,6,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step238577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238578⟩, step238579⟩, True.intro⟩, step238580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156738 : Forces 13 101 11 [2,1,0,0,6,0,7,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93638 : Forces 13 101 10 [2,1,0,0,6,0,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step156733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156734⟩, step156735⟩, True.intro⟩, step156736⟩, True.intro⟩, True.intro⟩, step156737⟩, step156738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45414 : Forces 13 101 9 [2,1,0,0,6,0,7,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93638
  decide +kernel

theorem step156739 : Forces 13 101 11 [2,1,0,0,6,0,7,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step333967 : Forces 13 101 13 [2,1,10,0,6,0,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step333968 : Forces 13 101 13 [2,1,10,12,6,0,7,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step429246 : Forces 13 101 15 [2,1,10,0,6,12,7,0,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step429247 : Forces 13 101 15 [2,1,10,14,6,12,7,0,8,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step443298 : Forces 13 101 16 [2,1,10,0,6,12,7,14,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443299 : Forces 13 101 16 [2,1,10,15,6,12,7,14,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step448925 : Forces 13 101 17 [2,1,10,0,6,12,7,14,8,15,5,4] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step448926 : Forces 13 101 17 [2,1,10,16,6,12,7,14,8,15,5,4] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step443300 : Forces 13 101 16 [2,1,10,0,6,12,7,14,8,15,5,4] [] Required := by
  refine splitGap ?_ step448925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429248 : Forces 13 101 15 [2,1,10,0,6,12,7,14,8,0,5,4] [] Required := by
  refine splitGap ?_ step443298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429249 : Forces 13 101 15 [2,1,10,0,6,12,7,0,8,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step396463 : Forces 13 101 14 [2,1,10,0,6,12,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step429246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429248⟩, True.intro⟩, step429249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333969 : Forces 13 101 13 [2,1,10,0,6,12,7,0,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396463
  decide +kernel

theorem step429250 : Forces 13 101 15 [2,1,10,0,6,0,7,12,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429251 : Forces 13 101 15 [2,1,10,14,6,0,7,12,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step429252 : Forces 13 101 15 [2,1,10,0,6,14,7,12,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step429253 : Forces 13 101 15 [2,1,10,0,6,0,7,12,8,14,5,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step396464 : Forces 13 101 14 [2,1,10,0,6,0,7,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step429250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429251⟩, True.intro⟩, step429252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333970 : Forces 13 101 13 [2,1,10,0,6,0,7,12,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396464
  decide +kernel

theorem step333971 : Forces 13 101 13 [2,1,10,0,6,0,7,0,8,12,5,4] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step238582 : Forces 13 101 12 [2,1,10,0,6,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step333967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step333968⟩, True.intro⟩, step333969⟩, True.intro⟩, step333970⟩, True.intro⟩, step333971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156740 : Forces 13 101 11 [2,1,10,0,6,0,7,0,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step238582
  decide +kernel

theorem step238583 : Forces 13 101 12 [2,1,0,10,6,0,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238584 : Forces 13 101 12 [2,1,11,10,6,0,7,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step333972 : Forces 13 101 13 [2,1,0,10,6,11,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333973 : Forces 13 101 13 [2,1,12,10,6,11,7,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step333974 : Forces 13 101 13 [2,1,0,10,6,11,7,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step333975 : Forces 13 101 13 [2,1,0,10,6,11,7,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238585 : Forces 13 101 12 [2,1,0,10,6,11,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step333972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333974⟩, True.intro⟩, step333975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333976 : Forces 13 101 13 [2,1,0,10,6,0,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333977 : Forces 13 101 13 [2,1,12,10,6,0,7,11,8,0,5,4] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143988)] ?_
  decide +kernel

theorem step333978 : Forces 13 101 13 [2,1,0,10,6,12,7,11,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step333979 : Forces 13 101 13 [2,1,0,10,6,0,7,11,8,12,5,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step238586 : Forces 13 101 12 [2,1,0,10,6,0,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step333976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333977⟩, True.intro⟩, True.intro⟩, step333978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238587 : Forces 13 101 12 [2,1,0,10,6,0,7,0,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156741 : Forces 13 101 11 [2,1,0,10,6,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238584⟩, True.intro⟩, True.intro⟩, step238585⟩, True.intro⟩, step238586⟩, True.intro⟩, step238587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238588 : Forces 13 101 12 [2,1,0,0,6,10,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step396465 : Forces 13 101 14 [2,1,11,0,6,10,7,0,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step396466 : Forces 13 101 14 [2,1,11,13,6,10,7,0,8,0,5,4] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step443301 : Forces 13 101 16 [2,1,11,0,6,10,7,13,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443302 : Forces 13 101 16 [2,1,11,15,6,10,7,13,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step443303 : Forces 13 101 16 [2,1,11,0,6,10,7,13,8,15,5,4] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step429254 : Forces 13 101 15 [2,1,11,0,6,10,7,13,8,0,5,4] [] Required := by
  refine splitGap ?_ step443301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396467 : Forces 13 101 14 [2,1,11,0,6,10,7,13,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429254
  decide +kernel

theorem step396468 : Forces 13 101 14 [2,1,11,0,6,10,7,0,8,13,5,4] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step333980 : Forces 13 101 13 [2,1,11,0,6,10,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step396465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396467⟩, True.intro⟩, step396468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238589 : Forces 13 101 12 [2,1,11,0,6,10,7,0,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step333980
  decide +kernel

theorem step238590 : Forces 13 101 12 [2,1,0,11,6,10,7,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step333981 : Forces 13 101 13 [2,1,0,0,6,10,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429255 : Forces 13 101 15 [2,1,12,0,6,10,7,11,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429256 : Forces 13 101 15 [2,1,12,14,6,10,7,11,8,0,5,4] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step429257 : Forces 13 101 15 [2,1,12,0,6,10,7,11,8,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step396469 : Forces 13 101 14 [2,1,12,0,6,10,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step429255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333982 : Forces 13 101 13 [2,1,12,0,6,10,7,11,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step396469
  decide +kernel

theorem step333983 : Forces 13 101 13 [2,1,0,12,6,10,7,11,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333984 : Forces 13 101 13 [2,1,0,0,6,10,7,11,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238591 : Forces 13 101 12 [2,1,0,0,6,10,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step333981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333982⟩, step333983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238592 : Forces 13 101 12 [2,1,0,0,6,10,7,0,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156742 : Forces 13 101 11 [2,1,0,0,6,10,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238589⟩, step238590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238591⟩, True.intro⟩, step238592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238593 : Forces 13 101 12 [2,1,0,0,6,0,7,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step396470 : Forces 13 101 14 [2,1,11,0,6,0,7,10,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step396471 : Forces 13 101 14 [2,1,11,13,6,0,7,10,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443304 : Forces 13 101 16 [2,1,11,0,6,13,7,10,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443305 : Forces 13 101 16 [2,1,11,15,6,13,7,10,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step443306 : Forces 13 101 16 [2,1,11,0,6,13,7,10,8,15,5,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step429258 : Forces 13 101 15 [2,1,11,0,6,13,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step443304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396472 : Forces 13 101 14 [2,1,11,0,6,13,7,10,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429258
  decide +kernel

theorem step396473 : Forces 13 101 14 [2,1,11,0,6,0,7,10,8,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step333985 : Forces 13 101 13 [2,1,11,0,6,0,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step396470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396471⟩, True.intro⟩, step396472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238594 : Forces 13 101 12 [2,1,11,0,6,0,7,10,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step333985
  decide +kernel

theorem step238595 : Forces 13 101 12 [2,1,0,11,6,0,7,10,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step238596 : Forces 13 101 12 [2,1,0,0,6,11,7,10,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238597 : Forces 13 101 12 [2,1,0,0,6,0,7,10,8,11,5,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step156743 : Forces 13 101 11 [2,1,0,0,6,0,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step238593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238594⟩, step238595⟩, True.intro⟩, step238596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238598 : Forces 13 101 12 [2,1,0,0,6,0,7,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step238599 : Forces 13 101 12 [2,1,11,0,6,0,7,0,8,10,5,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step333986 : Forces 13 101 13 [2,1,0,11,6,0,7,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333987 : Forces 13 101 13 [2,1,12,11,6,0,7,0,8,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step333988 : Forces 13 101 13 [2,1,0,11,6,12,7,0,8,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step333989 : Forces 13 101 13 [2,1,0,11,6,0,7,12,8,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238600 : Forces 13 101 12 [2,1,0,11,6,0,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step333986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333987⟩, True.intro⟩, True.intro⟩, step333988⟩, True.intro⟩, step333989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238601 : Forces 13 101 12 [2,1,0,0,6,11,7,0,8,10,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step238602 : Forces 13 101 12 [2,1,0,0,6,0,7,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156744 : Forces 13 101 11 [2,1,0,0,6,0,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step238598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238599⟩, step238600⟩, True.intro⟩, step238601⟩, True.intro⟩, step238602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93639 : Forces 13 101 10 [2,1,0,0,6,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step156739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156740⟩, step156741⟩, True.intro⟩, step156742⟩, True.intro⟩, step156743⟩, True.intro⟩, step156744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45415 : Forces 13 101 9 [2,1,0,0,6,0,7,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93639
  decide +kernel

theorem step156745 : Forces 13 101 11 [2,1,0,0,6,0,7,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step156746 : Forces 13 101 11 [2,1,10,0,6,0,7,0,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step238603 : Forces 13 101 12 [2,1,0,10,6,0,7,0,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238604 : Forces 13 101 12 [2,1,11,10,6,0,7,0,0,8,5,4] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step238605 : Forces 13 101 12 [2,1,0,10,6,11,7,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step333990 : Forces 13 101 13 [2,1,0,10,6,0,7,11,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333991 : Forces 13 101 13 [2,1,12,10,6,0,7,11,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333992 : Forces 13 101 13 [2,1,0,10,6,12,7,11,0,8,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step429259 : Forces 13 101 15 [2,1,0,10,6,0,7,11,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429260 : Forces 13 101 15 [2,1,14,10,6,0,7,11,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429261 : Forces 13 101 15 [2,1,0,10,6,14,7,11,12,8,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step396474 : Forces 13 101 14 [2,1,0,10,6,0,7,11,12,8,5,4] [] Required := by
  refine splitGap ?_ step429259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429260⟩, True.intro⟩, True.intro⟩, step429261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333993 : Forces 13 101 13 [2,1,0,10,6,0,7,11,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396474
  decide +kernel

theorem step238606 : Forces 13 101 12 [2,1,0,10,6,0,7,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step333990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333991⟩, True.intro⟩, True.intro⟩, step333992⟩, True.intro⟩, True.intro⟩, step333993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333994 : Forces 13 101 13 [2,1,0,10,6,0,7,0,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333995 : Forces 13 101 13 [2,1,12,10,6,0,7,0,11,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333996 : Forces 13 101 13 [2,1,0,10,6,12,7,0,11,8,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step333997 : Forces 13 101 13 [2,1,0,10,6,0,7,12,11,8,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step238607 : Forces 13 101 12 [2,1,0,10,6,0,7,0,11,8,5,4] [] Required := by
  refine splitGap ?_ step333994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333995⟩, True.intro⟩, True.intro⟩, step333996⟩, True.intro⟩, step333997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156747 : Forces 13 101 11 [2,1,0,10,6,0,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step238603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238604⟩, True.intro⟩, True.intro⟩, step238605⟩, True.intro⟩, step238606⟩, step238607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156748 : Forces 13 101 11 [2,1,0,0,6,10,7,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step156749 : Forces 13 101 11 [2,1,0,0,6,0,7,10,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step238608 : Forces 13 101 12 [2,1,0,0,6,0,7,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step238609 : Forces 13 101 12 [2,1,11,0,6,0,7,0,10,8,5,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step238610 : Forces 13 101 12 [2,1,0,11,6,0,7,0,10,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238611 : Forces 13 101 12 [2,1,0,0,6,11,7,0,10,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step238612 : Forces 13 101 12 [2,1,0,0,6,0,7,11,10,8,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156750 : Forces 13 101 11 [2,1,0,0,6,0,7,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step238608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238609⟩, step238610⟩, True.intro⟩, step238611⟩, True.intro⟩, step238612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93640 : Forces 13 101 10 [2,1,0,0,6,0,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step156745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156746⟩, step156747⟩, True.intro⟩, step156748⟩, True.intro⟩, step156749⟩, step156750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45416 : Forces 13 101 9 [2,1,0,0,6,0,7,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93640
  decide +kernel

theorem step20044 : Forces 13 101 8 [2,1,0,0,6,0,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45411⟩, step45412⟩, True.intro⟩, step45413⟩, True.intro⟩, step45414⟩, step45415⟩, step45416⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
