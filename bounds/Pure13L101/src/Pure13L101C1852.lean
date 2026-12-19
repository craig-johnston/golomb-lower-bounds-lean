import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45585 : Forces 13 101 9 [2,1,0,0,0,0,7,0,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45586 : Forces 13 101 9 [2,1,8,0,0,0,7,0,6,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157369 : Forces 13 101 11 [2,1,0,8,0,0,7,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157370 : Forces 13 101 11 [2,1,10,8,0,0,7,0,6,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step240077 : Forces 13 101 12 [2,1,0,8,10,0,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step240078 : Forces 13 101 12 [2,1,11,8,10,0,7,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step240079 : Forces 13 101 12 [2,1,0,8,10,11,7,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step240080 : Forces 13 101 12 [2,1,0,8,10,0,7,11,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335517 : Forces 13 101 13 [2,1,0,8,10,0,7,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step335518 : Forces 13 101 13 [2,1,12,8,10,0,7,0,6,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step335519 : Forces 13 101 13 [2,1,0,8,10,12,7,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step335520 : Forces 13 101 13 [2,1,0,8,10,0,7,12,6,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step240081 : Forces 13 101 12 [2,1,0,8,10,0,7,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step335517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335518⟩, True.intro⟩, True.intro⟩, step335519⟩, True.intro⟩, step335520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157371 : Forces 13 101 11 [2,1,0,8,10,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240078⟩, True.intro⟩, True.intro⟩, step240079⟩, True.intro⟩, step240080⟩, True.intro⟩, step240081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240082 : Forces 13 101 12 [2,1,0,8,0,10,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240083 : Forces 13 101 12 [2,1,11,8,0,10,7,0,6,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step335521 : Forces 13 101 13 [2,1,0,8,11,10,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335522 : Forces 13 101 13 [2,1,12,8,11,10,7,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step335523 : Forces 13 101 13 [2,1,0,8,11,10,7,12,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step335524 : Forces 13 101 13 [2,1,0,8,11,10,7,0,6,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step240084 : Forces 13 101 12 [2,1,0,8,11,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335523⟩, True.intro⟩, step335524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240085 : Forces 13 101 12 [2,1,0,8,0,10,7,11,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step240086 : Forces 13 101 12 [2,1,0,8,0,10,7,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157372 : Forces 13 101 11 [2,1,0,8,0,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240083⟩, True.intro⟩, step240084⟩, True.intro⟩, True.intro⟩, step240085⟩, True.intro⟩, step240086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240087 : Forces 13 101 12 [2,1,0,8,0,0,7,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step240088 : Forces 13 101 12 [2,1,11,8,0,0,7,10,6,0,5,4] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step335525 : Forces 13 101 13 [2,1,0,8,11,0,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step335526 : Forces 13 101 13 [2,1,12,8,11,0,7,10,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step335527 : Forces 13 101 13 [2,1,0,8,11,12,7,10,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step335528 : Forces 13 101 13 [2,1,0,8,11,0,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step240089 : Forces 13 101 12 [2,1,0,8,11,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335526⟩, True.intro⟩, True.intro⟩, step335527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335529 : Forces 13 101 13 [2,1,0,8,0,11,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335530 : Forces 13 101 13 [2,1,12,8,0,11,7,10,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step335531 : Forces 13 101 13 [2,1,0,8,12,11,7,10,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step335532 : Forces 13 101 13 [2,1,0,8,0,11,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step240090 : Forces 13 101 12 [2,1,0,8,0,11,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335530⟩, True.intro⟩, step335531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240091 : Forces 13 101 12 [2,1,0,8,0,0,7,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157373 : Forces 13 101 11 [2,1,0,8,0,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step240087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240088⟩, True.intro⟩, step240089⟩, step240090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157374 : Forces 13 101 11 [2,1,0,8,0,0,7,0,6,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step93744 : Forces 13 101 10 [2,1,0,8,0,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157370⟩, True.intro⟩, step157371⟩, step157372⟩, True.intro⟩, step157373⟩, True.intro⟩, step157374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45587 : Forces 13 101 9 [2,1,0,8,0,0,7,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93744
  decide +kernel

theorem step157375 : Forces 13 101 11 [2,1,0,0,8,0,7,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step335533 : Forces 13 101 13 [2,1,10,0,8,0,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step335534 : Forces 13 101 13 [2,1,10,12,8,0,7,0,6,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step429494 : Forces 13 101 15 [2,1,10,0,8,12,7,0,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step429495 : Forces 13 101 15 [2,1,10,14,8,12,7,0,6,0,5,4] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step429496 : Forces 13 101 15 [2,1,10,0,8,12,7,14,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step429497 : Forces 13 101 15 [2,1,10,0,8,12,7,0,6,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step397015 : Forces 13 101 14 [2,1,10,0,8,12,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step429494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429496⟩, True.intro⟩, step429497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335535 : Forces 13 101 13 [2,1,10,0,8,12,7,0,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step397015
  decide +kernel

theorem step429498 : Forces 13 101 15 [2,1,10,0,8,0,7,12,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429499 : Forces 13 101 15 [2,1,10,14,8,0,7,12,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443400 : Forces 13 101 16 [2,1,10,0,8,14,7,12,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443401 : Forces 13 101 16 [2,1,10,15,8,14,7,12,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step443402 : Forces 13 101 16 [2,1,10,0,8,14,7,12,6,15,5,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step429500 : Forces 13 101 15 [2,1,10,0,8,14,7,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step443400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429501 : Forces 13 101 15 [2,1,10,0,8,0,7,12,6,14,5,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step397016 : Forces 13 101 14 [2,1,10,0,8,0,7,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step429498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429499⟩, True.intro⟩, step429500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335536 : Forces 13 101 13 [2,1,10,0,8,0,7,12,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step397016
  decide +kernel

theorem step335537 : Forces 13 101 13 [2,1,10,0,8,0,7,0,6,12,5,4] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step240092 : Forces 13 101 12 [2,1,10,0,8,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step335534⟩, True.intro⟩, step335535⟩, True.intro⟩, step335536⟩, True.intro⟩, step335537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157376 : Forces 13 101 11 [2,1,10,0,8,0,7,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step240092
  decide +kernel

theorem step240093 : Forces 13 101 12 [2,1,0,10,8,0,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step240094 : Forces 13 101 12 [2,1,11,10,8,0,7,0,6,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step240095 : Forces 13 101 12 [2,1,0,10,8,11,7,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step240096 : Forces 13 101 12 [2,1,0,10,8,0,7,11,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335538 : Forces 13 101 13 [2,1,0,10,8,0,7,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step335539 : Forces 13 101 13 [2,1,12,10,8,0,7,0,6,11,5,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step335540 : Forces 13 101 13 [2,1,0,10,8,12,7,0,6,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step335541 : Forces 13 101 13 [2,1,0,10,8,0,7,12,6,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step240097 : Forces 13 101 12 [2,1,0,10,8,0,7,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step335538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335539⟩, True.intro⟩, True.intro⟩, step335540⟩, True.intro⟩, step335541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157377 : Forces 13 101 11 [2,1,0,10,8,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240094⟩, True.intro⟩, True.intro⟩, step240095⟩, True.intro⟩, step240096⟩, True.intro⟩, step240097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240098 : Forces 13 101 12 [2,1,0,0,8,10,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397017 : Forces 13 101 14 [2,1,11,0,8,10,7,0,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397018 : Forces 13 101 14 [2,1,11,13,8,10,7,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step443403 : Forces 13 101 16 [2,1,11,0,8,10,7,13,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443404 : Forces 13 101 16 [2,1,11,15,8,10,7,13,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step443405 : Forces 13 101 16 [2,1,11,0,8,10,7,13,6,15,5,4] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step429502 : Forces 13 101 15 [2,1,11,0,8,10,7,13,6,0,5,4] [] Required := by
  refine splitGap ?_ step443403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397019 : Forces 13 101 14 [2,1,11,0,8,10,7,13,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429502
  decide +kernel

theorem step397020 : Forces 13 101 14 [2,1,11,0,8,10,7,0,6,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step335542 : Forces 13 101 13 [2,1,11,0,8,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step397017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397019⟩, True.intro⟩, step397020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240099 : Forces 13 101 12 [2,1,11,0,8,10,7,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step335542
  decide +kernel

theorem step335543 : Forces 13 101 13 [2,1,0,11,8,10,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335544 : Forces 13 101 13 [2,1,12,11,8,10,7,0,6,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step335545 : Forces 13 101 13 [2,1,0,11,8,10,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335546 : Forces 13 101 13 [2,1,0,11,8,10,7,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step240100 : Forces 13 101 12 [2,1,0,11,8,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335545⟩, True.intro⟩, step335546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240101 : Forces 13 101 12 [2,1,0,0,8,10,7,11,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step240102 : Forces 13 101 12 [2,1,0,0,8,10,7,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157378 : Forces 13 101 11 [2,1,0,0,8,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240099⟩, step240100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240101⟩, True.intro⟩, step240102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240103 : Forces 13 101 12 [2,1,0,0,8,0,7,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step397021 : Forces 13 101 14 [2,1,11,0,8,0,7,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step443406 : Forces 13 101 16 [2,1,11,13,8,0,7,10,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step443407 : Forces 13 101 16 [2,1,11,13,8,15,7,10,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step443408 : Forces 13 101 16 [2,1,11,13,8,0,7,10,6,15,5,4] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step429503 : Forces 13 101 15 [2,1,11,13,8,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step443406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397022 : Forces 13 101 14 [2,1,11,13,8,0,7,10,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429503
  decide +kernel

theorem step443409 : Forces 13 101 16 [2,1,11,0,8,13,7,10,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443410 : Forces 13 101 16 [2,1,11,15,8,13,7,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step443411 : Forces 13 101 16 [2,1,11,0,8,13,7,10,6,15,5,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step429504 : Forces 13 101 15 [2,1,11,0,8,13,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step443409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397023 : Forces 13 101 14 [2,1,11,0,8,13,7,10,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429504
  decide +kernel

theorem step397024 : Forces 13 101 14 [2,1,11,0,8,0,7,10,6,13,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step335547 : Forces 13 101 13 [2,1,11,0,8,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step397021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397022⟩, True.intro⟩, step397023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240104 : Forces 13 101 12 [2,1,11,0,8,0,7,10,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step335547
  decide +kernel

theorem step335548 : Forces 13 101 13 [2,1,0,11,8,0,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step335549 : Forces 13 101 13 [2,1,12,11,8,0,7,10,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step335550 : Forces 13 101 13 [2,1,0,11,8,12,7,10,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step335551 : Forces 13 101 13 [2,1,0,11,8,0,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step240105 : Forces 13 101 12 [2,1,0,11,8,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335549⟩, True.intro⟩, True.intro⟩, step335550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335552 : Forces 13 101 13 [2,1,0,0,8,11,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429505 : Forces 13 101 15 [2,1,12,0,8,11,7,10,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429506 : Forces 13 101 15 [2,1,12,14,8,11,7,10,6,0,5,4] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step429507 : Forces 13 101 15 [2,1,12,0,8,11,7,10,6,14,5,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step397025 : Forces 13 101 14 [2,1,12,0,8,11,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step429505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335553 : Forces 13 101 13 [2,1,12,0,8,11,7,10,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step397025
  decide +kernel

theorem step397026 : Forces 13 101 14 [2,1,0,12,8,11,7,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397027 : Forces 13 101 14 [2,1,13,12,8,11,7,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step397028 : Forces 13 101 14 [2,1,0,12,8,11,7,10,6,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step335554 : Forces 13 101 13 [2,1,0,12,8,11,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step397026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335555 : Forces 13 101 13 [2,1,0,0,8,11,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step240106 : Forces 13 101 12 [2,1,0,0,8,11,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335553⟩, step335554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240107 : Forces 13 101 12 [2,1,0,0,8,0,7,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157379 : Forces 13 101 11 [2,1,0,0,8,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step240103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240104⟩, step240105⟩, True.intro⟩, step240106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240108 : Forces 13 101 12 [2,1,0,0,8,0,7,0,6,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step240109 : Forces 13 101 12 [2,1,11,0,8,0,7,0,6,10,5,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step240110 : Forces 13 101 12 [2,1,0,11,8,0,7,0,6,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240111 : Forces 13 101 12 [2,1,0,0,8,11,7,0,6,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step240112 : Forces 13 101 12 [2,1,0,0,8,0,7,11,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157380 : Forces 13 101 11 [2,1,0,0,8,0,7,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step240108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240109⟩, step240110⟩, True.intro⟩, step240111⟩, True.intro⟩, step240112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93745 : Forces 13 101 10 [2,1,0,0,8,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157376⟩, step157377⟩, True.intro⟩, step157378⟩, True.intro⟩, step157379⟩, True.intro⟩, step157380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45588 : Forces 13 101 9 [2,1,0,0,8,0,7,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93745
  decide +kernel

theorem step157381 : Forces 13 101 11 [2,1,0,0,0,8,7,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step157382 : Forces 13 101 11 [2,1,10,0,0,8,7,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step240113 : Forces 13 101 12 [2,1,0,10,0,8,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240114 : Forces 13 101 12 [2,1,11,10,0,8,7,0,6,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step335556 : Forces 13 101 13 [2,1,0,10,11,8,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335557 : Forces 13 101 13 [2,1,12,10,11,8,7,0,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step335558 : Forces 13 101 13 [2,1,0,10,11,8,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step335559 : Forces 13 101 13 [2,1,0,10,11,8,7,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step240115 : Forces 13 101 12 [2,1,0,10,11,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335558⟩, True.intro⟩, step335559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335560 : Forces 13 101 13 [2,1,0,10,0,8,7,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335561 : Forces 13 101 13 [2,1,12,10,0,8,7,11,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step397029 : Forces 13 101 14 [2,1,0,10,12,8,7,11,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397030 : Forces 13 101 14 [2,1,13,10,12,8,7,11,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step397031 : Forces 13 101 14 [2,1,0,10,12,8,7,11,6,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step335562 : Forces 13 101 13 [2,1,0,10,12,8,7,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step397029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335563 : Forces 13 101 13 [2,1,0,10,0,8,7,11,6,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step240116 : Forces 13 101 12 [2,1,0,10,0,8,7,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step335560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335561⟩, True.intro⟩, step335562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240117 : Forces 13 101 12 [2,1,0,10,0,8,7,0,6,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157383 : Forces 13 101 11 [2,1,0,10,0,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240114⟩, True.intro⟩, step240115⟩, True.intro⟩, True.intro⟩, step240116⟩, True.intro⟩, step240117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240118 : Forces 13 101 12 [2,1,0,0,10,8,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397032 : Forces 13 101 14 [2,1,11,0,10,8,7,0,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397033 : Forces 13 101 14 [2,1,11,13,10,8,7,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step448944 : Forces 13 101 17 [2,1,11,0,10,8,7,13,6,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448945 : Forces 13 101 17 [2,1,11,16,10,8,7,13,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step448946 : Forces 13 101 17 [2,1,11,0,10,8,7,13,6,16,5,4] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step443412 : Forces 13 101 16 [2,1,11,0,10,8,7,13,6,0,5,4] [] Required := by
  refine splitGap ?_ step448944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429508 : Forces 13 101 15 [2,1,11,0,10,8,7,13,6,0,5,4] [] Required := by
  refine advance 5 7 ?_ step443412
  decide +kernel

theorem step397034 : Forces 13 101 14 [2,1,11,0,10,8,7,13,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429508
  decide +kernel

theorem step397035 : Forces 13 101 14 [2,1,11,0,10,8,7,0,6,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step335564 : Forces 13 101 13 [2,1,11,0,10,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step397032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397034⟩, True.intro⟩, step397035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240119 : Forces 13 101 12 [2,1,11,0,10,8,7,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step335564
  decide +kernel

theorem step335565 : Forces 13 101 13 [2,1,0,11,10,8,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335566 : Forces 13 101 13 [2,1,12,11,10,8,7,0,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step335567 : Forces 13 101 13 [2,1,0,11,10,8,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335568 : Forces 13 101 13 [2,1,0,11,10,8,7,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step240120 : Forces 13 101 12 [2,1,0,11,10,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335567⟩, True.intro⟩, step335568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240121 : Forces 13 101 12 [2,1,0,0,10,8,7,11,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step335569 : Forces 13 101 13 [2,1,0,0,10,8,7,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step335570 : Forces 13 101 13 [2,1,12,0,10,8,7,0,6,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step335571 : Forces 13 101 13 [2,1,0,12,10,8,7,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step335572 : Forces 13 101 13 [2,1,0,0,10,8,7,12,6,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step240122 : Forces 13 101 12 [2,1,0,0,10,8,7,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step335569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335570⟩, step335571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157384 : Forces 13 101 11 [2,1,0,0,10,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240119⟩, step240120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240121⟩, True.intro⟩, step240122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240123 : Forces 13 101 12 [2,1,0,0,0,8,7,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240124 : Forces 13 101 12 [2,1,11,0,0,8,7,10,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step335573 : Forces 13 101 13 [2,1,0,11,0,8,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335574 : Forces 13 101 13 [2,1,12,11,0,8,7,10,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step335575 : Forces 13 101 13 [2,1,0,11,12,8,7,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step335576 : Forces 13 101 13 [2,1,0,11,0,8,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step240125 : Forces 13 101 12 [2,1,0,11,0,8,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335574⟩, True.intro⟩, step335575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335577 : Forces 13 101 13 [2,1,0,0,11,8,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335578 : Forces 13 101 13 [2,1,12,0,11,8,7,10,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step335579 : Forces 13 101 13 [2,1,0,12,11,8,7,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step335580 : Forces 13 101 13 [2,1,0,0,11,8,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step240126 : Forces 13 101 12 [2,1,0,0,11,8,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335578⟩, step335579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240127 : Forces 13 101 12 [2,1,0,0,0,8,7,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157385 : Forces 13 101 11 [2,1,0,0,0,8,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step240123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240124⟩, step240125⟩, step240126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157386 : Forces 13 101 11 [2,1,0,0,0,8,7,0,6,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93746 : Forces 13 101 10 [2,1,0,0,0,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157382⟩, step157383⟩, step157384⟩, True.intro⟩, True.intro⟩, step157385⟩, True.intro⟩, step157386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45589 : Forces 13 101 9 [2,1,0,0,0,8,7,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93746
  decide +kernel

theorem step157387 : Forces 13 101 11 [2,1,0,0,0,0,7,8,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step157388 : Forces 13 101 11 [2,1,10,0,0,0,7,8,6,0,5,4] [] Required := by
  refine priced 10001 [(1667,p 0x64b52489a58841842082102),(1666,p 0xa5287962108)] ?_
  decide +kernel

theorem step240128 : Forces 13 101 12 [2,1,0,10,0,0,7,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step240129 : Forces 13 101 12 [2,1,11,10,0,0,7,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step240130 : Forces 13 101 12 [2,1,0,10,11,0,7,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step335581 : Forces 13 101 13 [2,1,0,10,0,11,7,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335582 : Forces 13 101 13 [2,1,12,10,0,11,7,8,6,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step397036 : Forces 13 101 14 [2,1,0,10,12,11,7,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397037 : Forces 13 101 14 [2,1,13,10,12,11,7,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step397038 : Forces 13 101 14 [2,1,0,10,12,11,7,8,6,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step335583 : Forces 13 101 13 [2,1,0,10,12,11,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step397036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335584 : Forces 13 101 13 [2,1,0,10,0,11,7,8,6,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step240131 : Forces 13 101 12 [2,1,0,10,0,11,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335582⟩, True.intro⟩, step335583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240132 : Forces 13 101 12 [2,1,0,10,0,0,7,8,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157389 : Forces 13 101 11 [2,1,0,10,0,0,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step240128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240129⟩, True.intro⟩, step240130⟩, step240131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157390 : Forces 13 101 11 [2,1,0,0,10,0,7,8,6,0,5,4] [] Required := by
  refine priced 9999 [(476,p 0x19314918a40b51c992628f2c518828c2),(476,p 0x19314918a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step240133 : Forces 13 101 12 [2,1,0,0,0,10,7,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240134 : Forces 13 101 12 [2,1,11,0,0,10,7,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step335585 : Forces 13 101 13 [2,1,0,11,0,10,7,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335586 : Forces 13 101 13 [2,1,12,11,0,10,7,8,6,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step397039 : Forces 13 101 14 [2,1,0,11,12,10,7,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397040 : Forces 13 101 14 [2,1,13,11,12,10,7,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step397041 : Forces 13 101 14 [2,1,0,11,12,10,7,8,6,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step335587 : Forces 13 101 13 [2,1,0,11,12,10,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step397039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335588 : Forces 13 101 13 [2,1,0,11,0,10,7,8,6,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step240135 : Forces 13 101 12 [2,1,0,11,0,10,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335586⟩, True.intro⟩, step335587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240136 : Forces 13 101 12 [2,1,0,0,11,10,7,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step240137 : Forces 13 101 12 [2,1,0,0,0,10,7,8,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157391 : Forces 13 101 11 [2,1,0,0,0,10,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step240133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240134⟩, step240135⟩, step240136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157392 : Forces 13 101 11 [2,1,0,0,0,0,7,8,6,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93747 : Forces 13 101 10 [2,1,0,0,0,0,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step157387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157388⟩, step157389⟩, step157390⟩, step157391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45590 : Forces 13 101 9 [2,1,0,0,0,0,7,8,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93747
  decide +kernel

theorem step45591 : Forces 13 101 9 [2,1,0,0,0,0,7,0,6,8,5,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20077 : Forces 13 101 8 [2,1,0,0,0,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step45585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45586⟩, step45587⟩, step45588⟩, step45589⟩, True.intro⟩, step45590⟩, True.intro⟩, step45591⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
