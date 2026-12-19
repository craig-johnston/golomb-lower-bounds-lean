import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97011 : Forces 13 101 10 [3,1,0,0,0,0,6,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step97012 : Forces 13 101 10 [3,1,9,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58841842082102),(1666,p 0x84206962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step162468 : Forces 13 101 11 [3,1,0,9,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162469 : Forces 13 101 11 [3,1,10,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step248420 : Forces 13 101 12 [3,1,0,9,10,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248421 : Forces 13 101 12 [3,1,11,9,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step345301 : Forces 13 101 13 [3,1,0,9,10,11,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345302 : Forces 13 101 13 [3,1,12,9,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step402099 : Forces 13 101 14 [3,1,0,9,10,11,6,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402100 : Forces 13 101 14 [3,1,13,9,10,11,6,12,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step402101 : Forces 13 101 14 [3,1,0,9,10,11,6,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step345303 : Forces 13 101 13 [3,1,0,9,10,11,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step402099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345304 : Forces 13 101 13 [3,1,0,9,10,11,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248422 : Forces 13 101 12 [3,1,0,9,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step345301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345303⟩, True.intro⟩, step345304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248423 : Forces 13 101 12 [3,1,0,9,10,0,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step248424 : Forces 13 101 12 [3,1,0,9,10,0,6,0,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162470 : Forces 13 101 11 [3,1,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248421⟩, True.intro⟩, True.intro⟩, step248422⟩, True.intro⟩, step248423⟩, True.intro⟩, step248424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248425 : Forces 13 101 12 [3,1,0,9,0,10,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step402102 : Forces 13 101 14 [3,1,11,9,0,10,6,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step431263 : Forces 13 101 15 [3,1,11,9,13,10,6,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431264 : Forces 13 101 15 [3,1,11,9,13,10,6,14,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step431265 : Forces 13 101 15 [3,1,11,9,13,10,6,0,8,14,5,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step402103 : Forces 13 101 14 [3,1,11,9,13,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step431263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431264⟩, True.intro⟩, step431265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402104 : Forces 13 101 14 [3,1,11,9,0,10,6,13,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step402105 : Forces 13 101 14 [3,1,11,9,0,10,6,0,8,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step345305 : Forces 13 101 13 [3,1,11,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step402102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402103⟩, True.intro⟩, True.intro⟩, step402104⟩, True.intro⟩, step402105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248426 : Forces 13 101 12 [3,1,11,9,0,10,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step345305
  decide +kernel

theorem step345306 : Forces 13 101 13 [3,1,0,9,11,10,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345307 : Forces 13 101 13 [3,1,12,9,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step345308 : Forces 13 101 13 [3,1,0,9,11,10,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step345309 : Forces 13 101 13 [3,1,0,9,11,10,6,0,8,12,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step248427 : Forces 13 101 12 [3,1,0,9,11,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step345306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345308⟩, True.intro⟩, step345309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345310 : Forces 13 101 13 [3,1,0,9,0,10,6,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345311 : Forces 13 101 13 [3,1,12,9,0,10,6,11,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402106 : Forces 13 101 14 [3,1,0,9,12,10,6,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402107 : Forces 13 101 14 [3,1,13,9,12,10,6,11,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step402108 : Forces 13 101 14 [3,1,0,9,12,10,6,11,8,13,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step345312 : Forces 13 101 13 [3,1,0,9,12,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step402106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345313 : Forces 13 101 13 [3,1,0,9,0,10,6,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248428 : Forces 13 101 12 [3,1,0,9,0,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step345310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345311⟩, True.intro⟩, step345312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248429 : Forces 13 101 12 [3,1,0,9,0,10,6,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162471 : Forces 13 101 11 [3,1,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248426⟩, True.intro⟩, step248427⟩, True.intro⟩, True.intro⟩, step248428⟩, True.intro⟩, step248429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248430 : Forces 13 101 12 [3,1,0,9,0,0,6,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248431 : Forces 13 101 12 [3,1,11,9,0,0,6,10,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step345314 : Forces 13 101 13 [3,1,0,9,11,0,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345315 : Forces 13 101 13 [3,1,12,9,11,0,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345316 : Forces 13 101 13 [3,1,0,9,11,12,6,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step345317 : Forces 13 101 13 [3,1,0,9,11,0,6,10,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248432 : Forces 13 101 12 [3,1,0,9,11,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step345314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345315⟩, True.intro⟩, True.intro⟩, step345316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345318 : Forces 13 101 13 [3,1,0,9,0,11,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345319 : Forces 13 101 13 [3,1,12,9,0,11,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402109 : Forces 13 101 14 [3,1,0,9,12,11,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402110 : Forces 13 101 14 [3,1,13,9,12,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step402111 : Forces 13 101 14 [3,1,0,9,12,11,6,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step345320 : Forces 13 101 13 [3,1,0,9,12,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step402109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345321 : Forces 13 101 13 [3,1,0,9,0,11,6,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248433 : Forces 13 101 12 [3,1,0,9,0,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step345318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345319⟩, True.intro⟩, step345320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248434 : Forces 13 101 12 [3,1,0,9,0,0,6,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162472 : Forces 13 101 11 [3,1,0,9,0,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step248430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248431⟩, True.intro⟩, step248432⟩, step248433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248435 : Forces 13 101 12 [3,1,0,9,0,0,6,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step248436 : Forces 13 101 12 [3,1,11,9,0,0,6,0,8,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345322 : Forces 13 101 13 [3,1,0,9,11,0,6,0,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step345323 : Forces 13 101 13 [3,1,12,9,11,0,6,0,8,10,5,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step345324 : Forces 13 101 13 [3,1,0,9,11,12,6,0,8,10,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step345325 : Forces 13 101 13 [3,1,0,9,11,0,6,12,8,10,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step248437 : Forces 13 101 12 [3,1,0,9,11,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step345322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345323⟩, True.intro⟩, True.intro⟩, step345324⟩, True.intro⟩, step345325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248438 : Forces 13 101 12 [3,1,0,9,0,11,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step248439 : Forces 13 101 12 [3,1,0,9,0,0,6,11,8,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step162473 : Forces 13 101 11 [3,1,0,9,0,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step248435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248436⟩, True.intro⟩, step248437⟩, step248438⟩, True.intro⟩, step248439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97013 : Forces 13 101 10 [3,1,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162469⟩, True.intro⟩, step162470⟩, step162471⟩, True.intro⟩, step162472⟩, True.intro⟩, step162473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162474 : Forces 13 101 11 [3,1,0,0,9,0,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step345326 : Forces 13 101 13 [3,1,10,0,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step402112 : Forces 13 101 14 [3,1,10,12,9,0,6,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step402113 : Forces 13 101 14 [3,1,10,12,9,13,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step402114 : Forces 13 101 14 [3,1,10,12,9,0,6,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step402115 : Forces 13 101 14 [3,1,10,12,9,0,6,0,8,13,5,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step345327 : Forces 13 101 13 [3,1,10,12,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step402112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402113⟩, True.intro⟩, step402114⟩, True.intro⟩, step402115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402116 : Forces 13 101 14 [3,1,10,0,9,12,6,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step402117 : Forces 13 101 14 [3,1,10,13,9,12,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step402118 : Forces 13 101 14 [3,1,10,0,9,12,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step402119 : Forces 13 101 14 [3,1,10,0,9,12,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step345328 : Forces 13 101 13 [3,1,10,0,9,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step402116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402118⟩, True.intro⟩, step402119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402120 : Forces 13 101 14 [3,1,10,0,9,0,6,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step444106 : Forces 13 101 16 [3,1,10,13,9,0,6,12,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step444107 : Forces 13 101 16 [3,1,10,13,9,15,6,12,8,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step444108 : Forces 13 101 16 [3,1,10,13,9,0,6,12,8,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step431266 : Forces 13 101 15 [3,1,10,13,9,0,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step444106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402121 : Forces 13 101 14 [3,1,10,13,9,0,6,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431266
  decide +kernel

theorem step444109 : Forces 13 101 16 [3,1,10,0,9,13,6,12,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444110 : Forces 13 101 16 [3,1,10,15,9,13,6,12,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step444111 : Forces 13 101 16 [3,1,10,0,9,13,6,12,8,15,5,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step431267 : Forces 13 101 15 [3,1,10,0,9,13,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step444109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402122 : Forces 13 101 14 [3,1,10,0,9,13,6,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431267
  decide +kernel

theorem step402123 : Forces 13 101 14 [3,1,10,0,9,0,6,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step345329 : Forces 13 101 13 [3,1,10,0,9,0,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step402120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402121⟩, True.intro⟩, step402122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345330 : Forces 13 101 13 [3,1,10,0,9,0,6,0,8,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step248440 : Forces 13 101 12 [3,1,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step345326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step345327⟩, True.intro⟩, step345328⟩, True.intro⟩, step345329⟩, True.intro⟩, step345330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162475 : Forces 13 101 11 [3,1,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step248440
  decide +kernel

theorem step248441 : Forces 13 101 12 [3,1,0,10,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248442 : Forces 13 101 12 [3,1,11,10,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step345331 : Forces 13 101 13 [3,1,0,10,9,11,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345332 : Forces 13 101 13 [3,1,12,10,9,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step345333 : Forces 13 101 13 [3,1,0,10,9,11,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step345334 : Forces 13 101 13 [3,1,0,10,9,11,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248443 : Forces 13 101 12 [3,1,0,10,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step345331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345333⟩, True.intro⟩, step345334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248444 : Forces 13 101 12 [3,1,0,10,9,0,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step248445 : Forces 13 101 12 [3,1,0,10,9,0,6,0,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162476 : Forces 13 101 11 [3,1,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248442⟩, True.intro⟩, True.intro⟩, step248443⟩, True.intro⟩, step248444⟩, True.intro⟩, step248445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248446 : Forces 13 101 12 [3,1,0,0,9,10,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step402124 : Forces 13 101 14 [3,1,11,0,9,10,6,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step402125 : Forces 13 101 14 [3,1,11,13,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step402126 : Forces 13 101 14 [3,1,11,0,9,10,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step431268 : Forces 13 101 15 [3,1,11,0,9,10,6,0,8,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step431269 : Forces 13 101 15 [3,1,11,14,9,10,6,0,8,13,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step431270 : Forces 13 101 15 [3,1,11,0,9,10,6,14,8,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step402127 : Forces 13 101 14 [3,1,11,0,9,10,6,0,8,13,5,2] [] Required := by
  refine splitGap ?_ step431268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345335 : Forces 13 101 13 [3,1,11,0,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step402124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402126⟩, True.intro⟩, step402127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248447 : Forces 13 101 12 [3,1,11,0,9,10,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step345335
  decide +kernel

theorem step345336 : Forces 13 101 13 [3,1,0,11,9,10,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345337 : Forces 13 101 13 [3,1,12,11,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step345338 : Forces 13 101 13 [3,1,0,11,9,10,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step345339 : Forces 13 101 13 [3,1,0,11,9,10,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248448 : Forces 13 101 12 [3,1,0,11,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step345336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345338⟩, True.intro⟩, step345339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248449 : Forces 13 101 12 [3,1,0,0,9,10,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step248450 : Forces 13 101 12 [3,1,0,0,9,10,6,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162477 : Forces 13 101 11 [3,1,0,0,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248447⟩, step248448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248449⟩, True.intro⟩, step248450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248451 : Forces 13 101 12 [3,1,0,0,9,0,6,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step402128 : Forces 13 101 14 [3,1,11,0,9,0,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402129 : Forces 13 101 14 [3,1,11,13,9,0,6,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step431271 : Forces 13 101 15 [3,1,11,0,9,13,6,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431272 : Forces 13 101 15 [3,1,11,14,9,13,6,10,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step431273 : Forces 13 101 15 [3,1,11,0,9,13,6,10,8,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step402130 : Forces 13 101 14 [3,1,11,0,9,13,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step431271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402131 : Forces 13 101 14 [3,1,11,0,9,0,6,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step345340 : Forces 13 101 13 [3,1,11,0,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step402128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402129⟩, True.intro⟩, step402130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248452 : Forces 13 101 12 [3,1,11,0,9,0,6,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step345340
  decide +kernel

theorem step345341 : Forces 13 101 13 [3,1,0,11,9,0,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345342 : Forces 13 101 13 [3,1,12,11,9,0,6,10,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step345343 : Forces 13 101 13 [3,1,0,11,9,12,6,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step345344 : Forces 13 101 13 [3,1,0,11,9,0,6,10,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248453 : Forces 13 101 12 [3,1,0,11,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step345341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345342⟩, True.intro⟩, True.intro⟩, step345343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345345 : Forces 13 101 13 [3,1,0,0,9,11,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345346 : Forces 13 101 13 [3,1,12,0,9,11,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402132 : Forces 13 101 14 [3,1,0,12,9,11,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402133 : Forces 13 101 14 [3,1,13,12,9,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step402134 : Forces 13 101 14 [3,1,0,12,9,11,6,10,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345347 : Forces 13 101 13 [3,1,0,12,9,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step402132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345348 : Forces 13 101 13 [3,1,0,0,9,11,6,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248454 : Forces 13 101 12 [3,1,0,0,9,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step345345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345346⟩, step345347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248455 : Forces 13 101 12 [3,1,0,0,9,0,6,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162478 : Forces 13 101 11 [3,1,0,0,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step248451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248452⟩, step248453⟩, True.intro⟩, step248454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248456 : Forces 13 101 12 [3,1,0,0,9,0,6,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step248457 : Forces 13 101 12 [3,1,11,0,9,0,6,0,8,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345349 : Forces 13 101 13 [3,1,0,11,9,0,6,0,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step345350 : Forces 13 101 13 [3,1,12,11,9,0,6,0,8,10,5,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step345351 : Forces 13 101 13 [3,1,0,11,9,12,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step345352 : Forces 13 101 13 [3,1,0,11,9,0,6,12,8,10,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step248458 : Forces 13 101 12 [3,1,0,11,9,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step345349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345350⟩, True.intro⟩, True.intro⟩, step345351⟩, True.intro⟩, step345352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248459 : Forces 13 101 12 [3,1,0,0,9,11,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step248460 : Forces 13 101 12 [3,1,0,0,9,0,6,11,8,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step162479 : Forces 13 101 11 [3,1,0,0,9,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step248456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248457⟩, step248458⟩, True.intro⟩, step248459⟩, True.intro⟩, step248460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97014 : Forces 13 101 10 [3,1,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162475⟩, step162476⟩, True.intro⟩, step162477⟩, True.intro⟩, step162478⟩, True.intro⟩, step162479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162480 : Forces 13 101 11 [3,1,0,0,0,9,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step162481 : Forces 13 101 11 [3,1,10,0,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step248461 : Forces 13 101 12 [3,1,0,10,0,9,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step248462 : Forces 13 101 12 [3,1,11,10,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step345353 : Forces 13 101 13 [3,1,0,10,11,9,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345354 : Forces 13 101 13 [3,1,12,10,11,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step345355 : Forces 13 101 13 [3,1,0,10,11,9,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step345356 : Forces 13 101 13 [3,1,0,10,11,9,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step248463 : Forces 13 101 12 [3,1,0,10,11,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step345353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345355⟩, True.intro⟩, step345356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345357 : Forces 13 101 13 [3,1,0,10,0,9,6,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345358 : Forces 13 101 13 [3,1,12,10,0,9,6,11,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step402135 : Forces 13 101 14 [3,1,0,10,12,9,6,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402136 : Forces 13 101 14 [3,1,13,10,12,9,6,11,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step402137 : Forces 13 101 14 [3,1,0,10,12,9,6,11,8,13,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step345359 : Forces 13 101 13 [3,1,0,10,12,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step402135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345360 : Forces 13 101 13 [3,1,0,10,0,9,6,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248464 : Forces 13 101 12 [3,1,0,10,0,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step345357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345358⟩, True.intro⟩, step345359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345361 : Forces 13 101 13 [3,1,0,10,0,9,6,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step345362 : Forces 13 101 13 [3,1,12,10,0,9,6,0,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402138 : Forces 13 101 14 [3,1,0,10,12,9,6,0,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step402139 : Forces 13 101 14 [3,1,13,10,12,9,6,0,8,11,5,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step402140 : Forces 13 101 14 [3,1,0,10,12,9,6,13,8,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step345363 : Forces 13 101 13 [3,1,0,10,12,9,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step402138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345364 : Forces 13 101 13 [3,1,0,10,0,9,6,12,8,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step248465 : Forces 13 101 12 [3,1,0,10,0,9,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step345361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345362⟩, True.intro⟩, step345363⟩, True.intro⟩, True.intro⟩, step345364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162482 : Forces 13 101 11 [3,1,0,10,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248462⟩, True.intro⟩, step248463⟩, True.intro⟩, True.intro⟩, step248464⟩, True.intro⟩, step248465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248466 : Forces 13 101 12 [3,1,0,0,10,9,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step248467 : Forces 13 101 12 [3,1,11,0,10,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step345365 : Forces 13 101 13 [3,1,0,11,10,9,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step431274 : Forces 13 101 15 [3,1,12,11,10,9,6,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431275 : Forces 13 101 15 [3,1,12,11,10,9,6,14,8,0,5,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step431276 : Forces 13 101 15 [3,1,12,11,10,9,6,0,8,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402141 : Forces 13 101 14 [3,1,12,11,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step431274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431275⟩, True.intro⟩, step431276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345366 : Forces 13 101 13 [3,1,12,11,10,9,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402141
  decide +kernel

theorem step402142 : Forces 13 101 14 [3,1,0,11,10,9,6,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402143 : Forces 13 101 14 [3,1,13,11,10,9,6,12,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step402144 : Forces 13 101 14 [3,1,0,11,10,9,6,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step345367 : Forces 13 101 13 [3,1,0,11,10,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step402142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345368 : Forces 13 101 13 [3,1,0,11,10,9,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248468 : Forces 13 101 12 [3,1,0,11,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step345365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345367⟩, True.intro⟩, step345368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248469 : Forces 13 101 12 [3,1,0,0,10,9,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step248470 : Forces 13 101 12 [3,1,0,0,10,9,6,0,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step162483 : Forces 13 101 11 [3,1,0,0,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248467⟩, step248468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248469⟩, True.intro⟩, step248470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248471 : Forces 13 101 12 [3,1,0,0,0,9,6,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248472 : Forces 13 101 12 [3,1,11,0,0,9,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step345369 : Forces 13 101 13 [3,1,0,11,0,9,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345370 : Forces 13 101 13 [3,1,12,11,0,9,6,10,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step402145 : Forces 13 101 14 [3,1,0,11,12,9,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402146 : Forces 13 101 14 [3,1,13,11,12,9,6,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step402147 : Forces 13 101 14 [3,1,0,11,12,9,6,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step345371 : Forces 13 101 13 [3,1,0,11,12,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step402145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345372 : Forces 13 101 13 [3,1,0,11,0,9,6,10,8,12,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step248473 : Forces 13 101 12 [3,1,0,11,0,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step345369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345370⟩, True.intro⟩, step345371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345373 : Forces 13 101 13 [3,1,0,0,11,9,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345374 : Forces 13 101 13 [3,1,12,0,11,9,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402148 : Forces 13 101 14 [3,1,0,12,11,9,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402149 : Forces 13 101 14 [3,1,13,12,11,9,6,10,8,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step402150 : Forces 13 101 14 [3,1,0,12,11,9,6,10,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345375 : Forces 13 101 13 [3,1,0,12,11,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step402148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345376 : Forces 13 101 13 [3,1,0,0,11,9,6,10,8,12,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step248474 : Forces 13 101 12 [3,1,0,0,11,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step345373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345374⟩, step345375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248475 : Forces 13 101 12 [3,1,0,0,0,9,6,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162484 : Forces 13 101 11 [3,1,0,0,0,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step248471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248472⟩, step248473⟩, step248474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162485 : Forces 13 101 11 [3,1,0,0,0,9,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step97015 : Forces 13 101 10 [3,1,0,0,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162481⟩, step162482⟩, step162483⟩, True.intro⟩, True.intro⟩, step162484⟩, True.intro⟩, step162485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162486 : Forces 13 101 11 [3,1,0,0,0,0,6,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step162487 : Forces 13 101 11 [3,1,10,0,0,0,6,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step248476 : Forces 13 101 12 [3,1,0,10,0,0,6,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248477 : Forces 13 101 12 [3,1,11,10,0,0,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345377 : Forces 13 101 13 [3,1,0,10,11,0,6,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345378 : Forces 13 101 13 [3,1,12,10,11,0,6,9,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step345379 : Forces 13 101 13 [3,1,0,10,11,12,6,9,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step345380 : Forces 13 101 13 [3,1,0,10,11,0,6,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248478 : Forces 13 101 12 [3,1,0,10,11,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step345377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345378⟩, True.intro⟩, True.intro⟩, step345379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248479 : Forces 13 101 12 [3,1,0,10,0,11,6,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step248480 : Forces 13 101 12 [3,1,0,10,0,0,6,9,8,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step162488 : Forces 13 101 11 [3,1,0,10,0,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step248476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248477⟩, True.intro⟩, step248478⟩, step248479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248481 : Forces 13 101 12 [3,1,0,0,10,0,6,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248482 : Forces 13 101 12 [3,1,11,0,10,0,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345381 : Forces 13 101 13 [3,1,0,11,10,0,6,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345382 : Forces 13 101 13 [3,1,12,11,10,0,6,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step402151 : Forces 13 101 14 [3,1,0,11,10,12,6,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402152 : Forces 13 101 14 [3,1,13,11,10,12,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402153 : Forces 13 101 14 [3,1,0,11,10,12,6,9,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step345383 : Forces 13 101 13 [3,1,0,11,10,12,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step402151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345384 : Forces 13 101 13 [3,1,0,11,10,0,6,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248483 : Forces 13 101 12 [3,1,0,11,10,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step345381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345382⟩, True.intro⟩, True.intro⟩, step345383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248484 : Forces 13 101 12 [3,1,0,0,10,11,6,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step248485 : Forces 13 101 12 [3,1,0,0,10,0,6,9,8,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162489 : Forces 13 101 11 [3,1,0,0,10,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step248481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248482⟩, step248483⟩, True.intro⟩, step248484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248486 : Forces 13 101 12 [3,1,0,0,0,10,6,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248487 : Forces 13 101 12 [3,1,11,0,0,10,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345385 : Forces 13 101 13 [3,1,0,11,0,10,6,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345386 : Forces 13 101 13 [3,1,12,11,0,10,6,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step345387 : Forces 13 101 13 [3,1,0,11,12,10,6,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step345388 : Forces 13 101 13 [3,1,0,11,0,10,6,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248488 : Forces 13 101 12 [3,1,0,11,0,10,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step345385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345386⟩, True.intro⟩, step345387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345389 : Forces 13 101 13 [3,1,0,0,11,10,6,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345390 : Forces 13 101 13 [3,1,12,0,11,10,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step345391 : Forces 13 101 13 [3,1,0,12,11,10,6,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step345392 : Forces 13 101 13 [3,1,0,0,11,10,6,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248489 : Forces 13 101 12 [3,1,0,0,11,10,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step345389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345390⟩, step345391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248490 : Forces 13 101 12 [3,1,0,0,0,10,6,9,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162490 : Forces 13 101 11 [3,1,0,0,0,10,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step248486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248487⟩, step248488⟩, step248489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162491 : Forces 13 101 11 [3,1,0,0,0,0,6,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step97016 : Forces 13 101 10 [3,1,0,0,0,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step162486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162487⟩, step162488⟩, step162489⟩, step162490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162492 : Forces 13 101 11 [3,1,0,0,0,0,6,0,8,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step162493 : Forces 13 101 11 [3,1,10,0,0,0,6,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step248491 : Forces 13 101 12 [3,1,0,10,0,0,6,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step248492 : Forces 13 101 12 [3,1,11,10,0,0,6,0,8,9,5,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step345393 : Forces 13 101 13 [3,1,0,10,11,0,6,0,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step345394 : Forces 13 101 13 [3,1,12,10,11,0,6,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402154 : Forces 13 101 14 [3,1,0,10,11,12,6,0,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step402155 : Forces 13 101 14 [3,1,13,10,11,12,6,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402156 : Forces 13 101 14 [3,1,0,10,11,12,6,13,8,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step345395 : Forces 13 101 13 [3,1,0,10,11,12,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step402154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345396 : Forces 13 101 13 [3,1,0,10,11,0,6,12,8,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step248493 : Forces 13 101 12 [3,1,0,10,11,0,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step345393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345394⟩, True.intro⟩, True.intro⟩, step345395⟩, True.intro⟩, step345396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248494 : Forces 13 101 12 [3,1,0,10,0,11,6,0,8,9,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step248495 : Forces 13 101 12 [3,1,0,10,0,0,6,11,8,9,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step162494 : Forces 13 101 11 [3,1,0,10,0,0,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step248491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248492⟩, True.intro⟩, step248493⟩, step248494⟩, True.intro⟩, step248495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162495 : Forces 13 101 11 [3,1,0,0,10,0,6,0,8,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step162496 : Forces 13 101 11 [3,1,0,0,0,10,6,0,8,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step162497 : Forces 13 101 11 [3,1,0,0,0,0,6,10,8,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step97017 : Forces 13 101 10 [3,1,0,0,0,0,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step162492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162493⟩, step162494⟩, step162495⟩, step162496⟩, True.intro⟩, step162497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47221 : Forces 13 101 9 [3,1,0,0,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step97011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97012⟩, step97013⟩, step97014⟩, step97015⟩, True.intro⟩, step97016⟩, True.intro⟩, step97017⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
