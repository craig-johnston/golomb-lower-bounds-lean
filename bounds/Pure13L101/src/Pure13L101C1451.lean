import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40459 : Forces 13 101 9 [1,5,0,0,0,0,4,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step144935 : Forces 13 101 11 [1,5,8,0,0,0,4,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step223441 : Forces 13 101 12 [1,5,8,10,0,0,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step223442 : Forces 13 101 12 [1,5,8,10,11,0,4,0,3,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step316920 : Forces 13 101 13 [1,5,8,10,0,11,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316921 : Forces 13 101 13 [1,5,8,10,12,11,4,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step316922 : Forces 13 101 13 [1,5,8,10,0,11,4,12,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316923 : Forces 13 101 13 [1,5,8,10,0,11,4,0,3,12,7,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step223443 : Forces 13 101 12 [1,5,8,10,0,11,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316921⟩, True.intro⟩, True.intro⟩, step316922⟩, True.intro⟩, step316923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223444 : Forces 13 101 12 [1,5,8,10,0,0,4,11,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223445 : Forces 13 101 12 [1,5,8,10,0,0,4,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step144936 : Forces 13 101 11 [1,5,8,10,0,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223442⟩, step223443⟩, True.intro⟩, step223444⟩, True.intro⟩, step223445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223446 : Forces 13 101 12 [1,5,8,0,10,0,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step316924 : Forces 13 101 13 [1,5,8,11,10,0,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316925 : Forces 13 101 13 [1,5,8,11,10,12,4,0,3,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step316926 : Forces 13 101 13 [1,5,8,11,10,0,4,12,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step316927 : Forces 13 101 13 [1,5,8,11,10,0,4,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step223447 : Forces 13 101 12 [1,5,8,11,10,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316925⟩, True.intro⟩, step316926⟩, True.intro⟩, step316927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316928 : Forces 13 101 13 [1,5,8,0,10,11,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316929 : Forces 13 101 13 [1,5,8,12,10,11,4,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step316930 : Forces 13 101 13 [1,5,8,0,10,11,4,12,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316931 : Forces 13 101 13 [1,5,8,0,10,11,4,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step223448 : Forces 13 101 12 [1,5,8,0,10,11,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316930⟩, True.intro⟩, step316931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223449 : Forces 13 101 12 [1,5,8,0,10,0,4,11,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223450 : Forces 13 101 12 [1,5,8,0,10,0,4,0,3,11,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144937 : Forces 13 101 11 [1,5,8,0,10,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223447⟩, True.intro⟩, step223448⟩, True.intro⟩, step223449⟩, True.intro⟩, step223450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144938 : Forces 13 101 11 [1,5,8,0,0,10,4,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step144939 : Forces 13 101 11 [1,5,8,0,0,0,4,10,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144940 : Forces 13 101 11 [1,5,8,0,0,0,4,0,3,10,7,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step83998 : Forces 13 101 10 [1,5,8,0,0,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144936⟩, step144937⟩, step144938⟩, True.intro⟩, step144939⟩, True.intro⟩, step144940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40460 : Forces 13 101 9 [1,5,8,0,0,0,4,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83998
  decide +kernel

theorem step144941 : Forces 13 101 11 [1,5,0,8,0,0,4,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step223451 : Forces 13 101 12 [1,5,10,8,0,0,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step223452 : Forces 13 101 12 [1,5,10,8,11,0,4,0,3,0,7,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492a520e4c73143988),(666,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step223453 : Forces 13 101 12 [1,5,10,8,0,11,4,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step223454 : Forces 13 101 12 [1,5,10,8,0,0,4,11,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step223455 : Forces 13 101 12 [1,5,10,8,0,0,4,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step144942 : Forces 13 101 11 [1,5,10,8,0,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223452⟩, step223453⟩, True.intro⟩, step223454⟩, True.intro⟩, step223455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223456 : Forces 13 101 12 [1,5,0,8,10,0,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223457 : Forces 13 101 12 [1,5,11,8,10,0,4,0,3,0,7,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492a520e4c73143988),(666,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step316932 : Forces 13 101 13 [1,5,0,8,10,11,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316933 : Forces 13 101 13 [1,5,12,8,10,11,4,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step316934 : Forces 13 101 13 [1,5,0,8,10,11,4,12,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316935 : Forces 13 101 13 [1,5,0,8,10,11,4,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step223458 : Forces 13 101 12 [1,5,0,8,10,11,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316934⟩, True.intro⟩, step316935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223459 : Forces 13 101 12 [1,5,0,8,10,0,4,11,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step223460 : Forces 13 101 12 [1,5,0,8,10,0,4,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step144943 : Forces 13 101 11 [1,5,0,8,10,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223457⟩, True.intro⟩, True.intro⟩, step223458⟩, True.intro⟩, step223459⟩, True.intro⟩, step223460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223461 : Forces 13 101 12 [1,5,0,8,0,10,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step316936 : Forces 13 101 13 [1,5,11,8,0,10,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316937 : Forces 13 101 13 [1,5,11,8,12,10,4,0,3,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step316938 : Forces 13 101 13 [1,5,11,8,0,10,4,12,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step316939 : Forces 13 101 13 [1,5,11,8,0,10,4,0,3,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step223462 : Forces 13 101 12 [1,5,11,8,0,10,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316937⟩, True.intro⟩, True.intro⟩, step316938⟩, True.intro⟩, step316939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316940 : Forces 13 101 13 [1,5,0,8,11,10,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316941 : Forces 13 101 13 [1,5,12,8,11,10,4,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step316942 : Forces 13 101 13 [1,5,0,8,11,10,4,12,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step316943 : Forces 13 101 13 [1,5,0,8,11,10,4,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step223463 : Forces 13 101 12 [1,5,0,8,11,10,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316942⟩, True.intro⟩, step316943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223464 : Forces 13 101 12 [1,5,0,8,0,10,4,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step223465 : Forces 13 101 12 [1,5,0,8,0,10,4,0,3,11,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step144944 : Forces 13 101 11 [1,5,0,8,0,10,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223462⟩, True.intro⟩, step223463⟩, True.intro⟩, True.intro⟩, step223464⟩, True.intro⟩, step223465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223466 : Forces 13 101 12 [1,5,0,8,0,0,4,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step223467 : Forces 13 101 12 [1,5,11,8,0,0,4,10,3,0,7,2] [] Required := by
  refine collision 0 3 6 9 17 ?_
  decide +kernel

theorem step316944 : Forces 13 101 13 [1,5,0,8,11,0,4,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step316945 : Forces 13 101 13 [1,5,12,8,11,0,4,10,3,0,7,2] [] Required := by
  refine collision 1 3 6 9 17 ?_
  decide +kernel

theorem step316946 : Forces 13 101 13 [1,5,0,8,11,12,4,10,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step316947 : Forces 13 101 13 [1,5,0,8,11,0,4,10,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step223468 : Forces 13 101 12 [1,5,0,8,11,0,4,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step316944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316945⟩, True.intro⟩, True.intro⟩, step316946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316948 : Forces 13 101 13 [1,5,0,8,0,11,4,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316949 : Forces 13 101 13 [1,5,12,8,0,11,4,10,3,0,7,2] [] Required := by
  refine collision 1 3 6 9 17 ?_
  decide +kernel

theorem step316950 : Forces 13 101 13 [1,5,0,8,12,11,4,10,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step316951 : Forces 13 101 13 [1,5,0,8,0,11,4,10,3,12,7,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step223469 : Forces 13 101 12 [1,5,0,8,0,11,4,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step316948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316949⟩, True.intro⟩, step316950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223470 : Forces 13 101 12 [1,5,0,8,0,0,4,10,3,11,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step144945 : Forces 13 101 11 [1,5,0,8,0,0,4,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step223466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223467⟩, True.intro⟩, step223468⟩, step223469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223471 : Forces 13 101 12 [1,5,0,8,0,0,4,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step223472 : Forces 13 101 12 [1,5,11,8,0,0,4,0,3,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step223473 : Forces 13 101 12 [1,5,0,8,11,0,4,0,3,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step316952 : Forces 13 101 13 [1,5,0,8,0,11,4,0,3,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step316953 : Forces 13 101 13 [1,5,12,8,0,11,4,0,3,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step316954 : Forces 13 101 13 [1,5,0,8,12,11,4,0,3,10,7,2] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step316955 : Forces 13 101 13 [1,5,0,8,0,11,4,12,3,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step223474 : Forces 13 101 12 [1,5,0,8,0,11,4,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step316952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316953⟩, True.intro⟩, step316954⟩, True.intro⟩, True.intro⟩, step316955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223475 : Forces 13 101 12 [1,5,0,8,0,0,4,11,3,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step144946 : Forces 13 101 11 [1,5,0,8,0,0,4,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step223471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223472⟩, True.intro⟩, step223473⟩, step223474⟩, True.intro⟩, step223475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83999 : Forces 13 101 10 [1,5,0,8,0,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144942⟩, True.intro⟩, step144943⟩, step144944⟩, True.intro⟩, step144945⟩, True.intro⟩, step144946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40461 : Forces 13 101 9 [1,5,0,8,0,0,4,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83999
  decide +kernel

theorem step144947 : Forces 13 101 11 [1,5,0,0,8,0,4,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223476 : Forces 13 101 12 [1,5,10,0,8,0,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step316956 : Forces 13 101 13 [1,5,10,11,8,0,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316957 : Forces 13 101 13 [1,5,10,11,8,12,4,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step316958 : Forces 13 101 13 [1,5,10,11,8,0,4,12,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step316959 : Forces 13 101 13 [1,5,10,11,8,0,4,0,3,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step223477 : Forces 13 101 12 [1,5,10,11,8,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316957⟩, True.intro⟩, step316958⟩, True.intro⟩, step316959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223478 : Forces 13 101 12 [1,5,10,0,8,11,4,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step223479 : Forces 13 101 12 [1,5,10,0,8,0,4,11,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step223480 : Forces 13 101 12 [1,5,10,0,8,0,4,0,3,11,7,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step144948 : Forces 13 101 11 [1,5,10,0,8,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223477⟩, True.intro⟩, step223478⟩, True.intro⟩, step223479⟩, True.intro⟩, step223480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223481 : Forces 13 101 12 [1,5,0,10,8,0,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316960 : Forces 13 101 13 [1,5,11,10,8,0,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316961 : Forces 13 101 13 [1,5,11,10,8,12,4,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step316962 : Forces 13 101 13 [1,5,11,10,8,0,4,12,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step316963 : Forces 13 101 13 [1,5,11,10,8,0,4,0,3,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step223482 : Forces 13 101 12 [1,5,11,10,8,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316961⟩, True.intro⟩, step316962⟩, True.intro⟩, step316963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316964 : Forces 13 101 13 [1,5,0,10,8,11,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316965 : Forces 13 101 13 [1,5,12,10,8,11,4,0,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step316966 : Forces 13 101 13 [1,5,0,10,8,11,4,12,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316967 : Forces 13 101 13 [1,5,0,10,8,11,4,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step223483 : Forces 13 101 12 [1,5,0,10,8,11,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316966⟩, True.intro⟩, step316967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223484 : Forces 13 101 12 [1,5,0,10,8,0,4,11,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step223485 : Forces 13 101 12 [1,5,0,10,8,0,4,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step144949 : Forces 13 101 11 [1,5,0,10,8,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223482⟩, True.intro⟩, True.intro⟩, step223483⟩, True.intro⟩, step223484⟩, True.intro⟩, step223485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223486 : Forces 13 101 12 [1,5,0,0,8,10,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step316968 : Forces 13 101 13 [1,5,11,0,8,10,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386407 : Forces 13 101 14 [1,5,11,12,8,10,4,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386408 : Forces 13 101 14 [1,5,11,12,8,10,4,13,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step386409 : Forces 13 101 14 [1,5,11,12,8,10,4,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316969 : Forces 13 101 13 [1,5,11,12,8,10,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386408⟩, True.intro⟩, step386409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316970 : Forces 13 101 13 [1,5,11,0,8,10,4,12,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step316971 : Forces 13 101 13 [1,5,11,0,8,10,4,0,3,12,7,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step223487 : Forces 13 101 12 [1,5,11,0,8,10,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316970⟩, True.intro⟩, step316971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316972 : Forces 13 101 13 [1,5,0,11,8,10,4,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316973 : Forces 13 101 13 [1,5,12,11,8,10,4,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step316974 : Forces 13 101 13 [1,5,0,11,8,10,4,12,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step316975 : Forces 13 101 13 [1,5,0,11,8,10,4,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step223488 : Forces 13 101 12 [1,5,0,11,8,10,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316974⟩, True.intro⟩, step316975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223489 : Forces 13 101 12 [1,5,0,0,8,10,4,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step223490 : Forces 13 101 12 [1,5,0,0,8,10,4,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step144950 : Forces 13 101 11 [1,5,0,0,8,10,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223487⟩, step223488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223489⟩, True.intro⟩, step223490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144951 : Forces 13 101 11 [1,5,0,0,8,0,4,10,3,0,7,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c992628f2c518828c2),(455,p 0xe630b1c318818c2)] ?_
  decide +kernel

theorem step144952 : Forces 13 101 11 [1,5,0,0,8,0,4,0,3,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step84000 : Forces 13 101 10 [1,5,0,0,8,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144948⟩, step144949⟩, True.intro⟩, step144950⟩, True.intro⟩, step144951⟩, True.intro⟩, step144952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40462 : Forces 13 101 9 [1,5,0,0,8,0,4,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step84000
  decide +kernel

theorem step144953 : Forces 13 101 11 [1,5,0,0,0,8,4,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step223491 : Forces 13 101 12 [1,5,10,0,0,8,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step386410 : Forces 13 101 14 [1,5,10,11,0,8,4,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step386411 : Forces 13 101 14 [1,5,10,11,13,8,4,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step386412 : Forces 13 101 14 [1,5,10,11,0,8,4,13,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step386413 : Forces 13 101 14 [1,5,10,11,0,8,4,0,3,13,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step316976 : Forces 13 101 13 [1,5,10,11,0,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386411⟩, True.intro⟩, True.intro⟩, step386412⟩, True.intro⟩, step386413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223492 : Forces 13 101 12 [1,5,10,11,0,8,4,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316976
  decide +kernel

theorem step386414 : Forces 13 101 14 [1,5,10,0,11,8,4,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386415 : Forces 13 101 14 [1,5,10,13,11,8,4,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386416 : Forces 13 101 14 [1,5,10,0,11,8,4,13,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step386417 : Forces 13 101 14 [1,5,10,0,11,8,4,0,3,13,7,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step316977 : Forces 13 101 13 [1,5,10,0,11,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386416⟩, True.intro⟩, step386417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223493 : Forces 13 101 12 [1,5,10,0,11,8,4,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316977
  decide +kernel

theorem step223494 : Forces 13 101 12 [1,5,10,0,0,8,4,11,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step223495 : Forces 13 101 12 [1,5,10,0,0,8,4,0,3,11,7,2] [] Required := by
  refine priced 2 [(1,p 0x94206922106)] ?_
  decide +kernel

theorem step144954 : Forces 13 101 11 [1,5,10,0,0,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223492⟩, step223493⟩, True.intro⟩, True.intro⟩, step223494⟩, True.intro⟩, step223495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223496 : Forces 13 101 12 [1,5,0,10,0,8,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step386418 : Forces 13 101 14 [1,5,11,10,0,8,4,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step386419 : Forces 13 101 14 [1,5,11,10,13,8,4,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step386420 : Forces 13 101 14 [1,5,11,10,0,8,4,13,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step386421 : Forces 13 101 14 [1,5,11,10,0,8,4,0,3,13,7,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step316978 : Forces 13 101 13 [1,5,11,10,0,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386419⟩, True.intro⟩, True.intro⟩, step386420⟩, True.intro⟩, step386421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223497 : Forces 13 101 12 [1,5,11,10,0,8,4,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316978
  decide +kernel

theorem step386422 : Forces 13 101 14 [1,5,0,10,11,8,4,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386423 : Forces 13 101 14 [1,5,13,10,11,8,4,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386424 : Forces 13 101 14 [1,5,0,10,11,8,4,13,3,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step386425 : Forces 13 101 14 [1,5,0,10,11,8,4,0,3,13,7,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step316979 : Forces 13 101 13 [1,5,0,10,11,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386424⟩, True.intro⟩, step386425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223498 : Forces 13 101 12 [1,5,0,10,11,8,4,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316979
  decide +kernel

theorem step223499 : Forces 13 101 12 [1,5,0,10,0,8,4,11,3,0,7,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step223500 : Forces 13 101 12 [1,5,0,10,0,8,4,0,3,11,7,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2),(833,p 0x294a)] ?_
  decide +kernel

theorem step144955 : Forces 13 101 11 [1,5,0,10,0,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223497⟩, True.intro⟩, step223498⟩, True.intro⟩, True.intro⟩, step223499⟩, True.intro⟩, step223500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223501 : Forces 13 101 12 [1,5,0,0,10,8,4,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386426 : Forces 13 101 14 [1,5,11,0,10,8,4,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423443 : Forces 13 101 15 [1,5,11,13,10,8,4,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423444 : Forces 13 101 15 [1,5,11,13,10,8,4,14,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step423445 : Forces 13 101 15 [1,5,11,13,10,8,4,0,3,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step386427 : Forces 13 101 14 [1,5,11,13,10,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step423443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423444⟩, True.intro⟩, step423445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386428 : Forces 13 101 14 [1,5,11,0,10,8,4,13,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step386429 : Forces 13 101 14 [1,5,11,0,10,8,4,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316980 : Forces 13 101 13 [1,5,11,0,10,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386428⟩, True.intro⟩, step386429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223502 : Forces 13 101 12 [1,5,11,0,10,8,4,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316980
  decide +kernel

theorem step386430 : Forces 13 101 14 [1,5,0,11,10,8,4,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386431 : Forces 13 101 14 [1,5,13,11,10,8,4,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step386432 : Forces 13 101 14 [1,5,0,11,10,8,4,13,3,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step386433 : Forces 13 101 14 [1,5,0,11,10,8,4,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316981 : Forces 13 101 13 [1,5,0,11,10,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386432⟩, True.intro⟩, step386433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223503 : Forces 13 101 12 [1,5,0,11,10,8,4,0,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step316981
  decide +kernel

theorem step223504 : Forces 13 101 12 [1,5,0,0,10,8,4,11,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 18 ?_
  decide +kernel

theorem step223505 : Forces 13 101 12 [1,5,0,0,10,8,4,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step144956 : Forces 13 101 11 [1,5,0,0,10,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223502⟩, step223503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223504⟩, True.intro⟩, step223505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144957 : Forces 13 101 11 [1,5,0,0,0,8,4,10,3,0,7,2] [] Required := by
  refine priced 10001 [(357,p 0xc98a48c5205a8e4cf2c418820c2),(714,p 0x3262923cd24418820c2),(358,p 0x325a923cb24318818c2),(1785,p 0x59218c6)] ?_
  decide +kernel

theorem step144958 : Forces 13 101 11 [1,5,0,0,0,8,4,0,3,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cd24418820c2),(1,p 0x26420e3cb24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step84001 : Forces 13 101 10 [1,5,0,0,0,8,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144954⟩, step144955⟩, step144956⟩, True.intro⟩, True.intro⟩, step144957⟩, True.intro⟩, step144958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40463 : Forces 13 101 9 [1,5,0,0,0,8,4,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step84001
  decide +kernel

theorem step40464 : Forces 13 101 9 [1,5,0,0,0,0,4,8,3,0,7,2] [] Required := by
  refine priced 10004 [(435,p 0x326292314818a3954cf2c518828c2),(435,p 0x326292294814a3933cb24418820c2),(869,p 0x14a50f2c91c318818c2),(870,p 0x1a59218c6),(1739,p 0x162108)] ?_
  decide +kernel

theorem step40465 : Forces 13 101 9 [1,5,0,0,0,0,4,0,3,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step18265 : Forces 13 101 8 [1,5,0,0,0,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40460⟩, step40461⟩, step40462⟩, step40463⟩, True.intro⟩, step40464⟩, True.intro⟩, step40465⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
