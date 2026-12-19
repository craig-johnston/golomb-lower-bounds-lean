import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step137941 : Forces 13 101 11 [1,4,0,8,0,3,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214809 : Forces 13 101 12 [1,4,10,8,0,3,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step214810 : Forces 13 101 12 [1,4,10,8,11,3,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step214811 : Forces 13 101 12 [1,4,10,8,0,3,11,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step307425 : Forces 13 101 13 [1,4,10,8,0,3,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307426 : Forces 13 101 13 [1,4,10,8,12,3,0,11,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step307427 : Forces 13 101 13 [1,4,10,8,0,3,12,11,6,0,7,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step307428 : Forces 13 101 13 [1,4,10,8,0,3,0,11,6,12,7,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step214812 : Forces 13 101 12 [1,4,10,8,0,3,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step307425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307426⟩, True.intro⟩, step307427⟩, True.intro⟩, True.intro⟩, step307428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214813 : Forces 13 101 12 [1,4,10,8,0,3,0,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step137942 : Forces 13 101 11 [1,4,10,8,0,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step214809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214810⟩, True.intro⟩, step214811⟩, step214812⟩, True.intro⟩, step214813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214814 : Forces 13 101 12 [1,4,0,8,10,3,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step214815 : Forces 13 101 12 [1,4,11,8,10,3,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step307429 : Forces 13 101 13 [1,4,0,8,10,3,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step307430 : Forces 13 101 13 [1,4,12,8,10,3,11,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step307431 : Forces 13 101 13 [1,4,0,8,10,3,11,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step307432 : Forces 13 101 13 [1,4,0,8,10,3,11,0,6,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step214816 : Forces 13 101 12 [1,4,0,8,10,3,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step307429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307431⟩, True.intro⟩, step307432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307433 : Forces 13 101 13 [1,4,0,8,10,3,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307434 : Forces 13 101 13 [1,4,12,8,10,3,0,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step307435 : Forces 13 101 13 [1,4,0,8,10,3,12,11,6,0,7,2] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step307436 : Forces 13 101 13 [1,4,0,8,10,3,0,11,6,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step214817 : Forces 13 101 12 [1,4,0,8,10,3,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step307433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307435⟩, True.intro⟩, True.intro⟩, step307436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214818 : Forces 13 101 12 [1,4,0,8,10,3,0,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step137943 : Forces 13 101 11 [1,4,0,8,10,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step214814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214816⟩, step214817⟩, True.intro⟩, step214818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214819 : Forces 13 101 12 [1,4,0,8,0,3,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step307437 : Forces 13 101 13 [1,4,11,8,0,3,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step307438 : Forces 13 101 13 [1,4,11,8,12,3,10,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step419849 : Forces 13 101 15 [1,4,11,8,0,3,10,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step419850 : Forces 13 101 15 [1,4,11,8,14,3,10,12,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step419851 : Forces 13 101 15 [1,4,11,8,0,3,10,12,6,14,7,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step379866 : Forces 13 101 14 [1,4,11,8,0,3,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step419849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307439 : Forces 13 101 13 [1,4,11,8,0,3,10,12,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step379866
  decide +kernel

theorem step307440 : Forces 13 101 13 [1,4,11,8,0,3,10,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step214820 : Forces 13 101 12 [1,4,11,8,0,3,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step307437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307438⟩, True.intro⟩, True.intro⟩, step307439⟩, True.intro⟩, step307440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307441 : Forces 13 101 13 [1,4,0,8,11,3,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step307442 : Forces 13 101 13 [1,4,12,8,11,3,10,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step307443 : Forces 13 101 13 [1,4,0,8,11,3,10,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step307444 : Forces 13 101 13 [1,4,0,8,11,3,10,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step214821 : Forces 13 101 12 [1,4,0,8,11,3,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step307441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307443⟩, True.intro⟩, step307444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307445 : Forces 13 101 13 [1,4,0,8,0,3,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307446 : Forces 13 101 13 [1,4,12,8,0,3,10,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step419852 : Forces 13 101 15 [1,4,0,8,12,3,10,11,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419853 : Forces 13 101 15 [1,4,14,8,12,3,10,11,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step419854 : Forces 13 101 15 [1,4,0,8,12,3,10,11,6,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step379867 : Forces 13 101 14 [1,4,0,8,12,3,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step419852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307447 : Forces 13 101 13 [1,4,0,8,12,3,10,11,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step379867
  decide +kernel

theorem step307448 : Forces 13 101 13 [1,4,0,8,0,3,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step214822 : Forces 13 101 12 [1,4,0,8,0,3,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step307445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307446⟩, True.intro⟩, step307447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307449 : Forces 13 101 13 [1,4,0,8,0,3,10,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307450 : Forces 13 101 13 [1,4,12,8,0,3,10,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step307451 : Forces 13 101 13 [1,4,0,8,12,3,10,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step307452 : Forces 13 101 13 [1,4,0,8,0,3,10,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step214823 : Forces 13 101 12 [1,4,0,8,0,3,10,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step307449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307450⟩, True.intro⟩, step307451⟩, True.intro⟩, True.intro⟩, step307452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137944 : Forces 13 101 11 [1,4,0,8,0,3,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step214819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214820⟩, True.intro⟩, step214821⟩, True.intro⟩, True.intro⟩, step214822⟩, True.intro⟩, step214823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214824 : Forces 13 101 12 [1,4,0,8,0,3,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214825 : Forces 13 101 12 [1,4,11,8,0,3,0,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step307453 : Forces 13 101 13 [1,4,0,8,11,3,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307454 : Forces 13 101 13 [1,4,12,8,11,3,0,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step307455 : Forces 13 101 13 [1,4,0,8,11,3,12,10,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step307456 : Forces 13 101 13 [1,4,0,8,11,3,0,10,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step214826 : Forces 13 101 12 [1,4,0,8,11,3,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step307453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307455⟩, True.intro⟩, True.intro⟩, step307456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307457 : Forces 13 101 13 [1,4,0,8,0,3,11,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307458 : Forces 13 101 13 [1,4,12,8,0,3,11,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step379868 : Forces 13 101 14 [1,4,0,8,12,3,11,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step379869 : Forces 13 101 14 [1,4,13,8,12,3,11,10,6,0,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step379870 : Forces 13 101 14 [1,4,0,8,12,3,11,10,6,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step307459 : Forces 13 101 13 [1,4,0,8,12,3,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step379868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307460 : Forces 13 101 13 [1,4,0,8,0,3,11,10,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step214827 : Forces 13 101 12 [1,4,0,8,0,3,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step307457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307458⟩, True.intro⟩, step307459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307461 : Forces 13 101 13 [1,4,0,8,0,3,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307462 : Forces 13 101 13 [1,4,12,8,0,3,0,10,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step307463 : Forces 13 101 13 [1,4,0,8,12,3,0,10,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step307464 : Forces 13 101 13 [1,4,0,8,0,3,12,10,6,11,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step214828 : Forces 13 101 12 [1,4,0,8,0,3,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step307461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307462⟩, True.intro⟩, step307463⟩, True.intro⟩, step307464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137945 : Forces 13 101 11 [1,4,0,8,0,3,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step214824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214825⟩, True.intro⟩, step214826⟩, True.intro⟩, step214827⟩, True.intro⟩, True.intro⟩, step214828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214829 : Forces 13 101 12 [1,4,0,8,0,3,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214830 : Forces 13 101 12 [1,4,11,8,0,3,0,0,6,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step214831 : Forces 13 101 12 [1,4,0,8,11,3,0,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step307465 : Forces 13 101 13 [1,4,0,8,0,3,11,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307466 : Forces 13 101 13 [1,4,12,8,0,3,11,0,6,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step307467 : Forces 13 101 13 [1,4,0,8,12,3,11,0,6,10,7,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step307468 : Forces 13 101 13 [1,4,0,8,0,3,11,12,6,10,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step214832 : Forces 13 101 12 [1,4,0,8,0,3,11,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step307465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307466⟩, True.intro⟩, step307467⟩, True.intro⟩, True.intro⟩, step307468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214833 : Forces 13 101 12 [1,4,0,8,0,3,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step137946 : Forces 13 101 11 [1,4,0,8,0,3,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step214829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214830⟩, True.intro⟩, step214831⟩, True.intro⟩, step214832⟩, step214833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77710 : Forces 13 101 10 [1,4,0,8,0,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step137941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137942⟩, True.intro⟩, step137943⟩, True.intro⟩, step137944⟩, step137945⟩, True.intro⟩, step137946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36811 : Forces 13 101 9 [1,4,0,8,0,3,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77710
  decide +kernel

theorem step137947 : Forces 13 101 11 [1,4,0,0,8,3,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step307469 : Forces 13 101 13 [1,4,10,0,8,3,0,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step307470 : Forces 13 101 13 [1,4,10,12,8,3,0,0,6,0,7,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step307471 : Forces 13 101 13 [1,4,10,0,8,3,12,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step379871 : Forces 13 101 14 [1,4,10,0,8,3,0,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379872 : Forces 13 101 14 [1,4,10,13,8,3,0,12,6,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step379873 : Forces 13 101 14 [1,4,10,0,8,3,13,12,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step447057 : Forces 13 101 17 [1,4,10,0,8,3,0,12,6,13,7,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447058 : Forces 13 101 17 [1,4,10,16,8,3,0,12,6,13,7,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step447059 : Forces 13 101 17 [1,4,10,0,8,3,16,12,6,13,7,2] [] Required := by
  refine collision 6 8 8 12 28 ?_
  decide +kernel

theorem step439201 : Forces 13 101 16 [1,4,10,0,8,3,0,12,6,13,7,2] [] Required := by
  refine splitGap ?_ step447057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447058⟩, True.intro⟩, True.intro⟩, step447059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419855 : Forces 13 101 15 [1,4,10,0,8,3,0,12,6,13,7,2] [] Required := by
  refine advance 0 3 ?_ step439201
  decide +kernel

theorem step379874 : Forces 13 101 14 [1,4,10,0,8,3,0,12,6,13,7,2] [] Required := by
  refine advance 1 3 ?_ step419855
  decide +kernel

theorem step307472 : Forces 13 101 13 [1,4,10,0,8,3,0,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step379871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379872⟩, True.intro⟩, True.intro⟩, step379873⟩, True.intro⟩, True.intro⟩, step379874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379875 : Forces 13 101 14 [1,4,10,0,8,3,0,0,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step379876 : Forces 13 101 14 [1,4,10,13,8,3,0,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step379877 : Forces 13 101 14 [1,4,10,0,8,3,13,0,6,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step379878 : Forces 13 101 14 [1,4,10,0,8,3,0,13,6,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step307473 : Forces 13 101 13 [1,4,10,0,8,3,0,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step379875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379876⟩, True.intro⟩, True.intro⟩, step379877⟩, step379878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214834 : Forces 13 101 12 [1,4,10,0,8,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step307469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307470⟩, True.intro⟩, True.intro⟩, step307471⟩, step307472⟩, True.intro⟩, step307473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137948 : Forces 13 101 11 [1,4,10,0,8,3,0,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step214834
  decide +kernel

theorem step307474 : Forces 13 101 13 [1,4,0,10,8,3,0,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step307475 : Forces 13 101 13 [1,4,12,10,8,3,0,0,6,0,7,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step379879 : Forces 13 101 14 [1,4,0,10,8,3,12,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379880 : Forces 13 101 14 [1,4,13,10,8,3,12,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step419856 : Forces 13 101 15 [1,4,0,10,8,3,12,13,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419857 : Forces 13 101 15 [1,4,14,10,8,3,12,13,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step419858 : Forces 13 101 15 [1,4,0,10,8,3,12,13,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379881 : Forces 13 101 14 [1,4,0,10,8,3,12,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step419856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419859 : Forces 13 101 15 [1,4,0,10,8,3,12,0,6,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step419860 : Forces 13 101 15 [1,4,14,10,8,3,12,0,6,13,7,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step419861 : Forces 13 101 15 [1,4,0,10,8,3,12,14,6,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step379882 : Forces 13 101 14 [1,4,0,10,8,3,12,0,6,13,7,2] [] Required := by
  refine splitGap ?_ step419859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307476 : Forces 13 101 13 [1,4,0,10,8,3,12,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step379879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379881⟩, True.intro⟩, step379882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307477 : Forces 13 101 13 [1,4,0,10,8,3,0,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step307478 : Forces 13 101 13 [1,4,0,10,8,3,0,0,6,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step214835 : Forces 13 101 12 [1,4,0,10,8,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step307474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307476⟩, step307477⟩, True.intro⟩, step307478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137949 : Forces 13 101 11 [1,4,0,10,8,3,0,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step214835
  decide +kernel

theorem step307479 : Forces 13 101 13 [1,4,0,0,8,3,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step419862 : Forces 13 101 15 [1,4,12,0,8,3,10,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439202 : Forces 13 101 16 [1,4,12,14,8,3,10,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439203 : Forces 13 101 16 [1,4,12,14,8,3,10,15,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step439204 : Forces 13 101 16 [1,4,12,14,8,3,10,0,6,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step419863 : Forces 13 101 15 [1,4,12,14,8,3,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step439202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439203⟩, True.intro⟩, step439204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439205 : Forces 13 101 16 [1,4,12,0,8,3,10,14,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439206 : Forces 13 101 16 [1,4,12,15,8,3,10,14,6,0,7,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step439207 : Forces 13 101 16 [1,4,12,0,8,3,10,14,6,15,7,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step419864 : Forces 13 101 15 [1,4,12,0,8,3,10,14,6,0,7,2] [] Required := by
  refine splitGap ?_ step439205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419865 : Forces 13 101 15 [1,4,12,0,8,3,10,0,6,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step379883 : Forces 13 101 14 [1,4,12,0,8,3,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step419862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419864⟩, True.intro⟩, step419865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307480 : Forces 13 101 13 [1,4,12,0,8,3,10,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step379883
  decide +kernel

theorem step419866 : Forces 13 101 15 [1,4,0,12,8,3,10,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step439208 : Forces 13 101 16 [1,4,14,12,8,3,10,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439209 : Forces 13 101 16 [1,4,14,12,8,3,10,15,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step439210 : Forces 13 101 16 [1,4,14,12,8,3,10,0,6,15,7,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step419867 : Forces 13 101 15 [1,4,14,12,8,3,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step439208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439209⟩, True.intro⟩, step439210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419868 : Forces 13 101 15 [1,4,0,12,8,3,10,14,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step419869 : Forces 13 101 15 [1,4,0,12,8,3,10,0,6,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step379884 : Forces 13 101 14 [1,4,0,12,8,3,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step419866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419868⟩, True.intro⟩, step419869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307481 : Forces 13 101 13 [1,4,0,12,8,3,10,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step379884
  decide +kernel

theorem step419870 : Forces 13 101 15 [1,4,0,0,8,3,10,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step419871 : Forces 13 101 15 [1,4,14,0,8,3,10,12,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step419872 : Forces 13 101 15 [1,4,0,14,8,3,10,12,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step419873 : Forces 13 101 15 [1,4,0,0,8,3,10,12,6,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step379885 : Forces 13 101 14 [1,4,0,0,8,3,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step419870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419871⟩, step419872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307482 : Forces 13 101 13 [1,4,0,0,8,3,10,12,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step379885
  decide +kernel

theorem step307483 : Forces 13 101 13 [1,4,0,0,8,3,10,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step214836 : Forces 13 101 12 [1,4,0,0,8,3,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step307479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307480⟩, step307481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307482⟩, True.intro⟩, step307483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137950 : Forces 13 101 11 [1,4,0,0,8,3,10,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step214836
  decide +kernel

theorem step307484 : Forces 13 101 13 [1,4,0,0,8,3,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step307485 : Forces 13 101 13 [1,4,12,0,8,3,0,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step379886 : Forces 13 101 14 [1,4,0,12,8,3,0,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step379887 : Forces 13 101 14 [1,4,13,12,8,3,0,10,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step379888 : Forces 13 101 14 [1,4,0,12,8,3,13,10,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step379889 : Forces 13 101 14 [1,4,0,12,8,3,0,10,6,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step307486 : Forces 13 101 13 [1,4,0,12,8,3,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step379886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379888⟩, True.intro⟩, True.intro⟩, step379889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379890 : Forces 13 101 14 [1,4,0,0,8,3,12,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step419874 : Forces 13 101 15 [1,4,13,0,8,3,12,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419875 : Forces 13 101 15 [1,4,13,14,8,3,12,10,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step419876 : Forces 13 101 15 [1,4,13,0,8,3,12,10,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379891 : Forces 13 101 14 [1,4,13,0,8,3,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step419874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419877 : Forces 13 101 15 [1,4,0,13,8,3,12,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419878 : Forces 13 101 15 [1,4,14,13,8,3,12,10,6,0,7,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step419879 : Forces 13 101 15 [1,4,0,13,8,3,12,10,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379892 : Forces 13 101 14 [1,4,0,13,8,3,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step419877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379893 : Forces 13 101 14 [1,4,0,0,8,3,12,10,6,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step307487 : Forces 13 101 13 [1,4,0,0,8,3,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step379890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379891⟩, step379892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379894 : Forces 13 101 14 [1,4,0,0,8,3,0,10,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379895 : Forces 13 101 14 [1,4,13,0,8,3,0,10,6,12,7,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step379896 : Forces 13 101 14 [1,4,0,13,8,3,0,10,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step379897 : Forces 13 101 14 [1,4,0,0,8,3,13,10,6,12,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step307488 : Forces 13 101 13 [1,4,0,0,8,3,0,10,6,12,7,2] [] Required := by
  refine splitGap ?_ step379894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379895⟩, step379896⟩, True.intro⟩, True.intro⟩, step379897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214837 : Forces 13 101 12 [1,4,0,0,8,3,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step307484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307485⟩, step307486⟩, True.intro⟩, True.intro⟩, step307487⟩, True.intro⟩, True.intro⟩, step307488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137951 : Forces 13 101 11 [1,4,0,0,8,3,0,10,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step214837
  decide +kernel

theorem step307489 : Forces 13 101 13 [1,4,0,0,8,3,0,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step307490 : Forces 13 101 13 [1,4,12,0,8,3,0,0,6,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step307491 : Forces 13 101 13 [1,4,0,12,8,3,0,0,6,10,7,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step307492 : Forces 13 101 13 [1,4,0,0,8,3,12,0,6,10,7,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step379898 : Forces 13 101 14 [1,4,0,0,8,3,0,12,6,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379899 : Forces 13 101 14 [1,4,13,0,8,3,0,12,6,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step419880 : Forces 13 101 15 [1,4,0,13,8,3,0,12,6,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419881 : Forces 13 101 15 [1,4,14,13,8,3,0,12,6,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419882 : Forces 13 101 15 [1,4,0,13,8,3,14,12,6,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step379900 : Forces 13 101 14 [1,4,0,13,8,3,0,12,6,10,7,2] [] Required := by
  refine splitGap ?_ step419880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379901 : Forces 13 101 14 [1,4,0,0,8,3,13,12,6,10,7,2] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step307493 : Forces 13 101 13 [1,4,0,0,8,3,0,12,6,10,7,2] [] Required := by
  refine splitGap ?_ step379898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379899⟩, step379900⟩, True.intro⟩, True.intro⟩, step379901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214838 : Forces 13 101 12 [1,4,0,0,8,3,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step307489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307490⟩, step307491⟩, True.intro⟩, True.intro⟩, step307492⟩, step307493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137952 : Forces 13 101 11 [1,4,0,0,8,3,0,0,6,10,7,2] [] Required := by
  refine advance 4 6 ?_ step214838
  decide +kernel

theorem step77711 : Forces 13 101 10 [1,4,0,0,8,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step137947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137948⟩, step137949⟩, True.intro⟩, True.intro⟩, step137950⟩, step137951⟩, True.intro⟩, step137952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36812 : Forces 13 101 9 [1,4,0,0,8,3,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77711
  decide +kernel

theorem step137953 : Forces 13 101 11 [1,4,0,0,0,3,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step307494 : Forces 13 101 13 [1,4,10,0,0,3,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step379902 : Forces 13 101 14 [1,4,10,12,0,3,8,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step379903 : Forces 13 101 14 [1,4,10,12,13,3,8,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step379904 : Forces 13 101 14 [1,4,10,12,0,3,8,13,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step379905 : Forces 13 101 14 [1,4,10,12,0,3,8,0,6,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step307495 : Forces 13 101 13 [1,4,10,12,0,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step379902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379903⟩, True.intro⟩, True.intro⟩, step379904⟩, True.intro⟩, step379905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307496 : Forces 13 101 13 [1,4,10,0,12,3,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step379906 : Forces 13 101 14 [1,4,10,0,0,3,8,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step379907 : Forces 13 101 14 [1,4,10,13,0,3,8,12,6,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step379908 : Forces 13 101 14 [1,4,10,0,13,3,8,12,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step379909 : Forces 13 101 14 [1,4,10,0,0,3,8,12,6,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step307497 : Forces 13 101 13 [1,4,10,0,0,3,8,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step379906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379907⟩, step379908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379910 : Forces 13 101 14 [1,4,10,0,0,3,8,0,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step379911 : Forces 13 101 14 [1,4,10,13,0,3,8,0,6,12,7,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step379912 : Forces 13 101 14 [1,4,10,0,13,3,8,0,6,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step379913 : Forces 13 101 14 [1,4,10,0,0,3,8,13,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step307498 : Forces 13 101 13 [1,4,10,0,0,3,8,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step379910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379911⟩, step379912⟩, True.intro⟩, True.intro⟩, step379913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214839 : Forces 13 101 12 [1,4,10,0,0,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step307494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307495⟩, step307496⟩, True.intro⟩, True.intro⟩, step307497⟩, True.intro⟩, step307498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137954 : Forces 13 101 11 [1,4,10,0,0,3,8,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step214839
  decide +kernel

theorem step307499 : Forces 13 101 13 [1,4,0,10,0,3,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step379914 : Forces 13 101 14 [1,4,12,10,0,3,8,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step379915 : Forces 13 101 14 [1,4,12,10,13,3,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step379916 : Forces 13 101 14 [1,4,12,10,0,3,8,13,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step379917 : Forces 13 101 14 [1,4,12,10,0,3,8,0,6,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step307500 : Forces 13 101 13 [1,4,12,10,0,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step379914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379915⟩, True.intro⟩, True.intro⟩, step379916⟩, True.intro⟩, step379917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379918 : Forces 13 101 14 [1,4,0,10,12,3,8,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379919 : Forces 13 101 14 [1,4,13,10,12,3,8,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step419883 : Forces 13 101 15 [1,4,0,10,12,3,8,13,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419884 : Forces 13 101 15 [1,4,14,10,12,3,8,13,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step419885 : Forces 13 101 15 [1,4,0,10,12,3,8,13,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379920 : Forces 13 101 14 [1,4,0,10,12,3,8,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step419883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379921 : Forces 13 101 14 [1,4,0,10,12,3,8,0,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step307501 : Forces 13 101 13 [1,4,0,10,12,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step379918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379920⟩, True.intro⟩, step379921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379922 : Forces 13 101 14 [1,4,0,10,0,3,8,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379923 : Forces 13 101 14 [1,4,13,10,0,3,8,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379924 : Forces 13 101 14 [1,4,0,10,13,3,8,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step379925 : Forces 13 101 14 [1,4,0,10,0,3,8,12,6,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step307502 : Forces 13 101 13 [1,4,0,10,0,3,8,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step379922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379923⟩, True.intro⟩, step379924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379926 : Forces 13 101 14 [1,4,0,10,0,3,8,0,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379927 : Forces 13 101 14 [1,4,13,10,0,3,8,0,6,12,7,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step419886 : Forces 13 101 15 [1,4,0,10,13,3,8,0,6,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step419887 : Forces 13 101 15 [1,4,14,10,13,3,8,0,6,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step419888 : Forces 13 101 15 [1,4,0,10,13,3,8,14,6,12,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step379928 : Forces 13 101 14 [1,4,0,10,13,3,8,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step419886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379929 : Forces 13 101 14 [1,4,0,10,0,3,8,13,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step307503 : Forces 13 101 13 [1,4,0,10,0,3,8,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step379926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379927⟩, True.intro⟩, step379928⟩, True.intro⟩, True.intro⟩, step379929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214840 : Forces 13 101 12 [1,4,0,10,0,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step307499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307500⟩, True.intro⟩, step307501⟩, True.intro⟩, True.intro⟩, step307502⟩, True.intro⟩, step307503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137955 : Forces 13 101 11 [1,4,0,10,0,3,8,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step214840
  decide +kernel

theorem step307504 : Forces 13 101 13 [1,4,0,0,10,3,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step419889 : Forces 13 101 15 [1,4,12,0,10,3,8,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439211 : Forces 13 101 16 [1,4,12,14,10,3,8,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439212 : Forces 13 101 16 [1,4,12,14,10,3,8,15,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step439213 : Forces 13 101 16 [1,4,12,14,10,3,8,0,6,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step419890 : Forces 13 101 15 [1,4,12,14,10,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step439211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439212⟩, True.intro⟩, step439213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439214 : Forces 13 101 16 [1,4,12,0,10,3,8,14,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439215 : Forces 13 101 16 [1,4,12,15,10,3,8,14,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step439216 : Forces 13 101 16 [1,4,12,0,10,3,8,14,6,15,7,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step419891 : Forces 13 101 15 [1,4,12,0,10,3,8,14,6,0,7,2] [] Required := by
  refine splitGap ?_ step439214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419892 : Forces 13 101 15 [1,4,12,0,10,3,8,0,6,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step379930 : Forces 13 101 14 [1,4,12,0,10,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step419889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419891⟩, True.intro⟩, step419892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307505 : Forces 13 101 13 [1,4,12,0,10,3,8,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step379930
  decide +kernel

theorem step419893 : Forces 13 101 15 [1,4,0,12,10,3,8,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step439217 : Forces 13 101 16 [1,4,14,12,10,3,8,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439218 : Forces 13 101 16 [1,4,14,12,10,3,8,15,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step439219 : Forces 13 101 16 [1,4,14,12,10,3,8,0,6,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step419894 : Forces 13 101 15 [1,4,14,12,10,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step439217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439218⟩, True.intro⟩, step439219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419895 : Forces 13 101 15 [1,4,0,12,10,3,8,14,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step419896 : Forces 13 101 15 [1,4,0,12,10,3,8,0,6,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step379931 : Forces 13 101 14 [1,4,0,12,10,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step419893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419895⟩, True.intro⟩, step419896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307506 : Forces 13 101 13 [1,4,0,12,10,3,8,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step379931
  decide +kernel

theorem step419897 : Forces 13 101 15 [1,4,0,0,10,3,8,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step419898 : Forces 13 101 15 [1,4,14,0,10,3,8,12,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step439220 : Forces 13 101 16 [1,4,0,14,10,3,8,12,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439221 : Forces 13 101 16 [1,4,15,14,10,3,8,12,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step439222 : Forces 13 101 16 [1,4,0,14,10,3,8,12,6,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step419899 : Forces 13 101 15 [1,4,0,14,10,3,8,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step439220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419900 : Forces 13 101 15 [1,4,0,0,10,3,8,12,6,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step379932 : Forces 13 101 14 [1,4,0,0,10,3,8,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step419897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419898⟩, step419899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307507 : Forces 13 101 13 [1,4,0,0,10,3,8,12,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step379932
  decide +kernel

theorem step307508 : Forces 13 101 13 [1,4,0,0,10,3,8,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step214841 : Forces 13 101 12 [1,4,0,0,10,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step307504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307505⟩, step307506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307507⟩, True.intro⟩, step307508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137956 : Forces 13 101 11 [1,4,0,0,10,3,8,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step214841
  decide +kernel

theorem step307509 : Forces 13 101 13 [1,4,0,0,0,3,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step307510 : Forces 13 101 13 [1,4,12,0,0,3,8,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step379933 : Forces 13 101 14 [1,4,0,12,0,3,8,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379934 : Forces 13 101 14 [1,4,13,12,0,3,8,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step379935 : Forces 13 101 14 [1,4,0,12,13,3,8,10,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step379936 : Forces 13 101 14 [1,4,0,12,0,3,8,10,6,13,7,2] [] Required := by
  refine priced 9996 [(270,p 0x2649483c618830c2),(1081,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step307511 : Forces 13 101 13 [1,4,0,12,0,3,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step379933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379934⟩, True.intro⟩, step379935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379937 : Forces 13 101 14 [1,4,0,0,12,3,8,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379938 : Forces 13 101 14 [1,4,13,0,12,3,8,10,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step419901 : Forces 13 101 15 [1,4,0,13,12,3,8,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419902 : Forces 13 101 15 [1,4,14,13,12,3,8,10,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step419903 : Forces 13 101 15 [1,4,0,13,12,3,8,10,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step379939 : Forces 13 101 14 [1,4,0,13,12,3,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step419901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379940 : Forces 13 101 14 [1,4,0,0,12,3,8,10,6,13,7,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step307512 : Forces 13 101 13 [1,4,0,0,12,3,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step379937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379938⟩, step379939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307513 : Forces 13 101 13 [1,4,0,0,0,3,8,10,6,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step214842 : Forces 13 101 12 [1,4,0,0,0,3,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step307509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307510⟩, step307511⟩, step307512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137957 : Forces 13 101 11 [1,4,0,0,0,3,8,10,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step214842
  decide +kernel

theorem step307514 : Forces 13 101 13 [1,4,0,0,0,3,8,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step307515 : Forces 13 101 13 [1,4,12,0,0,3,8,0,6,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step379941 : Forces 13 101 14 [1,4,0,12,0,3,8,0,6,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379942 : Forces 13 101 14 [1,4,13,12,0,3,8,0,6,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step379943 : Forces 13 101 14 [1,4,0,12,13,3,8,0,6,10,7,2] [] Required := by
  refine collision 3 5 8 12 25 ?_
  decide +kernel

theorem step379944 : Forces 13 101 14 [1,4,0,12,0,3,8,13,6,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step307516 : Forces 13 101 13 [1,4,0,12,0,3,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step379941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379942⟩, True.intro⟩, step379943⟩, True.intro⟩, True.intro⟩, step379944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307517 : Forces 13 101 13 [1,4,0,0,12,3,8,0,6,10,7,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step307518 : Forces 13 101 13 [1,4,0,0,0,3,8,12,6,10,7,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step214843 : Forces 13 101 12 [1,4,0,0,0,3,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step307514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307515⟩, step307516⟩, step307517⟩, True.intro⟩, True.intro⟩, step307518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137958 : Forces 13 101 11 [1,4,0,0,0,3,8,0,6,10,7,2] [] Required := by
  refine advance 5 7 ?_ step214843
  decide +kernel

theorem step77712 : Forces 13 101 10 [1,4,0,0,0,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step137953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137954⟩, step137955⟩, step137956⟩, True.intro⟩, True.intro⟩, step137957⟩, True.intro⟩, step137958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36813 : Forces 13 101 9 [1,4,0,0,0,3,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77712
  decide +kernel

end Pure13L101
