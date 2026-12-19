import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97486 : Forces 13 101 10 [4,1,0,0,0,7,3,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step97487 : Forces 13 101 10 [4,1,9,0,0,7,3,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step250288 : Forces 13 101 12 [4,1,0,9,0,7,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step250289 : Forces 13 101 12 [4,1,11,9,0,7,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x32ca64a0e21061e3148),(667,p 0x329a6420e21061e3148)] ?_
  decide +kernel

theorem step250290 : Forces 13 101 12 [4,1,0,9,11,7,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xcb29928388418420a24418820c2)] ?_
  decide +kernel

theorem step347213 : Forces 13 101 13 [4,1,0,9,0,7,3,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step347214 : Forces 13 101 13 [4,1,12,9,0,7,3,11,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step347215 : Forces 13 101 13 [4,1,0,9,12,7,3,11,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step347216 : Forces 13 101 13 [4,1,0,9,0,7,3,11,12,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(417,p 0x1931491e314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step402940 : Forces 13 101 14 [4,1,0,9,0,7,3,11,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402941 : Forces 13 101 14 [4,1,13,9,0,7,3,11,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step402942 : Forces 13 101 14 [4,1,0,9,13,7,3,11,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step444295 : Forces 13 101 16 [4,1,0,9,0,7,3,11,13,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step444296 : Forces 13 101 16 [4,1,15,9,0,7,3,11,13,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step444297 : Forces 13 101 16 [4,1,0,9,15,7,3,11,13,12,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step431626 : Forces 13 101 15 [4,1,0,9,0,7,3,11,13,12,6,2] [] Required := by
  refine splitGap ?_ step444295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444296⟩, True.intro⟩, step444297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402943 : Forces 13 101 14 [4,1,0,9,0,7,3,11,13,12,6,2] [] Required := by
  refine advance 6 8 ?_ step431626
  decide +kernel

theorem step347217 : Forces 13 101 13 [4,1,0,9,0,7,3,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step402940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402941⟩, True.intro⟩, step402942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250291 : Forces 13 101 12 [4,1,0,9,0,7,3,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step347213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347214⟩, True.intro⟩, step347215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347216⟩, step347217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250292 : Forces 13 101 12 [4,1,0,9,0,7,3,0,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step347218 : Forces 13 101 13 [4,1,0,9,0,7,3,0,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step347219 : Forces 13 101 13 [4,1,12,9,0,7,3,0,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step347220 : Forces 13 101 13 [4,1,0,9,12,7,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step402944 : Forces 13 101 14 [4,1,0,9,0,7,3,12,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402945 : Forces 13 101 14 [4,1,13,9,0,7,3,12,0,11,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step402946 : Forces 13 101 14 [4,1,0,9,13,7,3,12,0,11,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step431627 : Forces 13 101 15 [4,1,0,9,0,7,3,12,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step431628 : Forces 13 101 15 [4,1,14,9,0,7,3,12,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step431629 : Forces 13 101 15 [4,1,0,9,14,7,3,12,13,11,6,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step402947 : Forces 13 101 14 [4,1,0,9,0,7,3,12,13,11,6,2] [] Required := by
  refine splitGap ?_ step431627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431628⟩, True.intro⟩, step431629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347221 : Forces 13 101 13 [4,1,0,9,0,7,3,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step402944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402945⟩, True.intro⟩, step402946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347222 : Forces 13 101 13 [4,1,0,9,0,7,3,0,12,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step250293 : Forces 13 101 12 [4,1,0,9,0,7,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step347218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347219⟩, True.intro⟩, step347220⟩, True.intro⟩, True.intro⟩, step347221⟩, step347222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163407 : Forces 13 101 11 [4,1,0,9,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step250288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250289⟩, True.intro⟩, step250290⟩, True.intro⟩, True.intro⟩, step250291⟩, step250292⟩, step250293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97488 : Forces 13 101 10 [4,1,0,9,0,7,3,0,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step163407
  decide +kernel

theorem step250294 : Forces 13 101 12 [4,1,0,0,9,7,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step250295 : Forces 13 101 12 [4,1,11,0,9,7,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step250296 : Forces 13 101 12 [4,1,0,11,9,7,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xcb29928388418420a24418820c2)] ?_
  decide +kernel

theorem step250297 : Forces 13 101 12 [4,1,0,0,9,7,3,11,0,0,6,2] [] Required := by
  refine priced 9993 [(370,p 0x1964c4a0624e312618929344818838c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step347223 : Forces 13 101 13 [4,1,0,0,9,7,3,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step347224 : Forces 13 101 13 [4,1,12,0,9,7,3,0,11,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a493250712830841478a41852082102),(2,p 0x529444841c2108)] ?_
  decide +kernel

theorem step347225 : Forces 13 101 13 [4,1,0,12,9,7,3,0,11,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a24418820c2),(834,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step347226 : Forces 13 101 13 [4,1,0,0,9,7,3,12,11,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520628e314614a2933c718838c2),(1,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step347227 : Forces 13 101 13 [4,1,0,0,9,7,3,0,11,12,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x13210710830b1c318818c2),(1666,p 0x890838b1c318818c2)] ?_
  decide +kernel

theorem step250298 : Forces 13 101 12 [4,1,0,0,9,7,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step347223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347224⟩, step347225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347226⟩, True.intro⟩, step347227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250299 : Forces 13 101 12 [4,1,0,0,9,7,3,0,0,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step163408 : Forces 13 101 11 [4,1,0,0,9,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step250294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250295⟩, step250296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250297⟩, step250298⟩, step250299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97489 : Forces 13 101 10 [4,1,0,0,9,7,3,0,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step163408
  decide +kernel

theorem step97490 : Forces 13 101 10 [4,1,0,0,0,7,3,9,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x1525291648e18c4),(1,p 0x152529162108)] ?_
  decide +kernel

theorem step250300 : Forces 13 101 12 [4,1,0,0,0,7,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step250301 : Forces 13 101 12 [4,1,11,0,0,7,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x14a5112107162108),(1429,p 0x294a)] ?_
  decide +kernel

theorem step250302 : Forces 13 101 12 [4,1,0,11,0,7,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e250622394824418820c2),(834,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step347228 : Forces 13 101 13 [4,1,0,0,11,7,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431630 : Forces 13 101 15 [4,1,12,0,11,7,3,0,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444298 : Forces 13 101 16 [4,1,12,14,11,7,3,0,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444299 : Forces 13 101 16 [4,1,12,14,11,7,3,15,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step444300 : Forces 13 101 16 [4,1,12,14,11,7,3,0,9,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step431631 : Forces 13 101 15 [4,1,12,14,11,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step444298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444299⟩, True.intro⟩, step444300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431632 : Forces 13 101 15 [4,1,12,0,11,7,3,14,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step444301 : Forces 13 101 16 [4,1,12,0,11,7,3,0,9,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step449136 : Forces 13 101 17 [4,1,12,15,11,7,3,0,9,14,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a),(1,p 0x4c941c420c),(1,p 0x26420e)] ?_
  decide +kernel

theorem step449137 : Forces 13 101 17 [4,1,12,15,11,7,3,16,9,14,6,2] [] Required := by
  refine collision 2 6 7 11 45 ?_
  decide +kernel

theorem step444302 : Forces 13 101 16 [4,1,12,15,11,7,3,0,9,14,6,2] [] Required := by
  refine splitGap ?_ step449136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444303 : Forces 13 101 16 [4,1,12,0,11,7,3,15,9,14,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step431633 : Forces 13 101 15 [4,1,12,0,11,7,3,0,9,14,6,2] [] Required := by
  refine splitGap ?_ step444301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402948 : Forces 13 101 14 [4,1,12,0,11,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step431630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431632⟩, True.intro⟩, step431633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347229 : Forces 13 101 13 [4,1,12,0,11,7,3,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step402948
  decide +kernel

theorem step347230 : Forces 13 101 13 [4,1,0,12,11,7,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a24418820c2),(834,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step347231 : Forces 13 101 13 [4,1,0,0,11,7,3,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step347232 : Forces 13 101 13 [4,1,0,0,11,7,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step250303 : Forces 13 101 12 [4,1,0,0,11,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step347228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347229⟩, step347230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347231⟩, True.intro⟩, step347232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250304 : Forces 13 101 12 [4,1,0,0,0,7,3,11,9,0,6,2] [] Required := by
  refine priced 9999 [(385,p 0x64c524529044f24418820c2),(384,p 0x64c524529044d24418820c2),(385,p 0x32629244d24418820c2),(384,p 0x3262923cd24418820c2),(385,p 0x1a48e18c4)] ?_
  decide +kernel

theorem step250305 : Forces 13 101 12 [4,1,0,0,0,7,3,0,9,11,6,2] [] Required := by
  refine priced 5 [(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step163409 : Forces 13 101 11 [4,1,0,0,0,7,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step250300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250301⟩, step250302⟩, step250303⟩, True.intro⟩, True.intro⟩, step250304⟩, True.intro⟩, step250305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97491 : Forces 13 101 10 [4,1,0,0,0,7,3,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step163409
  decide +kernel

theorem step250306 : Forces 13 101 12 [4,1,0,0,0,7,3,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step250307 : Forces 13 101 12 [4,1,11,0,0,7,3,0,0,9,6,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x55121071e2108)] ?_
  decide +kernel

theorem step347233 : Forces 13 101 13 [4,1,0,11,0,7,3,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step347234 : Forces 13 101 13 [4,1,12,11,0,7,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347235 : Forces 13 101 13 [4,1,0,11,12,7,3,0,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x1544841c420c1c318818c2)] ?_
  decide +kernel

theorem step347236 : Forces 13 101 13 [4,1,0,11,0,7,3,12,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step347237 : Forces 13 101 13 [4,1,0,11,0,7,3,0,12,9,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step250308 : Forces 13 101 12 [4,1,0,11,0,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step347233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347234⟩, True.intro⟩, step347235⟩, True.intro⟩, True.intro⟩, step347236⟩, step347237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250309 : Forces 13 101 12 [4,1,0,0,11,7,3,0,0,9,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x553210710830b1c318818c2),(1666,p 0x2a890838b1c318818c2),(1667,p 0x94a42108)] ?_
  decide +kernel

theorem step250310 : Forces 13 101 12 [4,1,0,0,0,7,3,11,0,9,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x2a4a503cb1c318818c2),(1666,p 0x2a4a503491c318818c2)] ?_
  decide +kernel

theorem step250311 : Forces 13 101 12 [4,1,0,0,0,7,3,0,11,9,6,2] [] Required := by
  refine priced 5 [(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step163410 : Forces 13 101 11 [4,1,0,0,0,7,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step250306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250307⟩, step250308⟩, step250309⟩, True.intro⟩, True.intro⟩, step250310⟩, step250311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97492 : Forces 13 101 10 [4,1,0,0,0,7,3,0,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step163410
  decide +kernel

theorem step47564 : Forces 13 101 9 [4,1,0,0,0,7,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97487⟩, step97488⟩, step97489⟩, True.intro⟩, True.intro⟩, step97490⟩, step97491⟩, step97492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20757 : Forces 13 101 8 [4,1,0,0,0,7,3,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47564
  decide +kernel

theorem step97493 : Forces 13 101 10 [4,1,0,0,0,0,3,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step97494 : Forces 13 101 10 [4,1,9,0,0,0,3,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step250312 : Forces 13 101 12 [4,1,0,9,0,0,3,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250313 : Forces 13 101 12 [4,1,11,9,0,0,3,7,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step347238 : Forces 13 101 13 [4,1,0,9,11,0,3,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347239 : Forces 13 101 13 [4,1,12,9,11,0,3,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xca64a50252722318a),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step402949 : Forces 13 101 14 [4,1,0,9,11,12,3,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step402950 : Forces 13 101 14 [4,1,13,9,11,12,3,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step402951 : Forces 13 101 14 [4,1,0,9,11,12,3,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step431634 : Forces 13 101 15 [4,1,0,9,11,12,3,7,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431635 : Forces 13 101 15 [4,1,14,9,11,12,3,7,0,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step431636 : Forces 13 101 15 [4,1,0,9,11,12,3,7,14,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step402952 : Forces 13 101 14 [4,1,0,9,11,12,3,7,0,13,6,2] [] Required := by
  refine splitGap ?_ step431634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347240 : Forces 13 101 13 [4,1,0,9,11,12,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step402949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402951⟩, step402952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402953 : Forces 13 101 14 [4,1,0,9,11,0,3,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step402954 : Forces 13 101 14 [4,1,13,9,11,0,3,7,12,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step431637 : Forces 13 101 15 [4,1,0,9,11,13,3,7,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step431638 : Forces 13 101 15 [4,1,14,9,11,13,3,7,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step431639 : Forces 13 101 15 [4,1,0,9,11,13,3,7,12,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step402955 : Forces 13 101 14 [4,1,0,9,11,13,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step431637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402956 : Forces 13 101 14 [4,1,0,9,11,0,3,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step347241 : Forces 13 101 13 [4,1,0,9,11,0,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step402953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402954⟩, True.intro⟩, True.intro⟩, step402955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347242 : Forces 13 101 13 [4,1,0,9,11,0,3,7,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250314 : Forces 13 101 12 [4,1,0,9,11,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step347238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347239⟩, True.intro⟩, True.intro⟩, step347240⟩, True.intro⟩, True.intro⟩, step347241⟩, step347242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347243 : Forces 13 101 13 [4,1,0,9,0,11,3,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step347244 : Forces 13 101 13 [4,1,12,9,0,11,3,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step347245 : Forces 13 101 13 [4,1,0,9,12,11,3,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step347246 : Forces 13 101 13 [4,1,0,9,0,11,3,7,12,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x64c524629031472641482c518828c2),(1250,p 0x1929491e294824418818c2)] ?_
  decide +kernel

theorem step402957 : Forces 13 101 14 [4,1,0,9,0,11,3,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402958 : Forces 13 101 14 [4,1,13,9,0,11,3,7,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step444304 : Forces 13 101 16 [4,1,0,9,13,11,3,7,0,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444305 : Forces 13 101 16 [4,1,15,9,13,11,3,7,0,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step444306 : Forces 13 101 16 [4,1,0,9,13,11,3,7,15,12,6,2] [] Required := by
  refine collision 3 6 8 11 33 ?_
  decide +kernel

theorem step431640 : Forces 13 101 15 [4,1,0,9,13,11,3,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step444304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402959 : Forces 13 101 14 [4,1,0,9,13,11,3,7,0,12,6,2] [] Required := by
  refine advance 5 7 ?_ step431640
  decide +kernel

theorem step402960 : Forces 13 101 14 [4,1,0,9,0,11,3,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step347247 : Forces 13 101 13 [4,1,0,9,0,11,3,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step402957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402958⟩, True.intro⟩, step402959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250315 : Forces 13 101 12 [4,1,0,9,0,11,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step347243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347244⟩, True.intro⟩, step347245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347246⟩, step347247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250316 : Forces 13 101 12 [4,1,0,9,0,0,3,7,11,0,6,2] [] Required := by
  refine priced 9999 [(247,p 0x19314918a40c51c9a641482c518828c2),(123,p 0x19314918a40b51c9a641482c518828c2),(247,p 0x19314918a40b51c9a239482c518828c2),(741,p 0x64a52489e294824418820c2)] ?_
  decide +kernel

theorem step347248 : Forces 13 101 13 [4,1,0,9,0,0,3,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step347249 : Forces 13 101 13 [4,1,12,9,0,0,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step402961 : Forces 13 101 14 [4,1,0,9,12,0,3,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step402962 : Forces 13 101 14 [4,1,13,9,12,0,3,7,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0398c)] ?_
  decide +kernel

theorem step431641 : Forces 13 101 15 [4,1,0,9,12,13,3,7,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431642 : Forces 13 101 15 [4,1,14,9,12,13,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step431643 : Forces 13 101 15 [4,1,0,9,12,13,3,7,14,11,6,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step402963 : Forces 13 101 14 [4,1,0,9,12,13,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step431641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402964 : Forces 13 101 14 [4,1,0,9,12,0,3,7,13,11,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step347250 : Forces 13 101 13 [4,1,0,9,12,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step402961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402962⟩, True.intro⟩, True.intro⟩, step402963⟩, True.intro⟩, True.intro⟩, step402964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402965 : Forces 13 101 14 [4,1,0,9,0,12,3,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402966 : Forces 13 101 14 [4,1,13,9,0,12,3,7,0,11,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step402967 : Forces 13 101 14 [4,1,0,9,13,12,3,7,0,11,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step402968 : Forces 13 101 14 [4,1,0,9,0,12,3,7,13,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step347251 : Forces 13 101 13 [4,1,0,9,0,12,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step402965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402966⟩, True.intro⟩, step402967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347252 : Forces 13 101 13 [4,1,0,9,0,0,3,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step250317 : Forces 13 101 12 [4,1,0,9,0,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step347248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347249⟩, True.intro⟩, step347250⟩, step347251⟩, True.intro⟩, True.intro⟩, step347252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163411 : Forces 13 101 11 [4,1,0,9,0,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step250312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250313⟩, True.intro⟩, step250314⟩, step250315⟩, True.intro⟩, True.intro⟩, step250316⟩, step250317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97495 : Forces 13 101 10 [4,1,0,9,0,0,3,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step163411
  decide +kernel

theorem step250318 : Forces 13 101 12 [4,1,0,0,9,0,3,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250319 : Forces 13 101 12 [4,1,11,0,9,0,3,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step347253 : Forces 13 101 13 [4,1,0,11,9,0,3,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347254 : Forces 13 101 13 [4,1,12,11,9,0,3,7,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0xcaa4a50252722398a),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step402969 : Forces 13 101 14 [4,1,0,11,9,12,3,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step402970 : Forces 13 101 14 [4,1,13,11,9,12,3,7,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step402971 : Forces 13 101 14 [4,1,0,11,9,12,3,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step402972 : Forces 13 101 14 [4,1,0,11,9,12,3,7,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step347255 : Forces 13 101 13 [4,1,0,11,9,12,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step402969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402971⟩, step402972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402973 : Forces 13 101 14 [4,1,0,11,9,0,3,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step444307 : Forces 13 101 16 [4,1,13,11,9,0,3,7,12,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step444308 : Forces 13 101 16 [4,1,13,11,9,15,3,7,12,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step444309 : Forces 13 101 16 [4,1,13,11,9,0,3,7,12,15,6,2] [] Required := by
  refine collision 2 5 8 11 33 ?_
  decide +kernel

theorem step431644 : Forces 13 101 15 [4,1,13,11,9,0,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step444307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402974 : Forces 13 101 14 [4,1,13,11,9,0,3,7,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step431644
  decide +kernel

theorem step402975 : Forces 13 101 14 [4,1,0,11,9,13,3,7,12,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step402976 : Forces 13 101 14 [4,1,0,11,9,0,3,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step347256 : Forces 13 101 13 [4,1,0,11,9,0,3,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step402973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402974⟩, True.intro⟩, True.intro⟩, step402975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347257 : Forces 13 101 13 [4,1,0,11,9,0,3,7,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250320 : Forces 13 101 12 [4,1,0,11,9,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step347253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347254⟩, True.intro⟩, True.intro⟩, step347255⟩, True.intro⟩, True.intro⟩, step347256⟩, step347257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250321 : Forces 13 101 12 [4,1,0,0,9,11,3,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step250322 : Forces 13 101 12 [4,1,0,0,9,0,3,7,11,0,6,2] [] Required := by
  refine priced 9998 [(612,p 0x19314918a40c51c99262912c518828c2),(204,p 0x19314918a40c51c990628f2c518828c2),(204,p 0x294a0e63091c318818c2),(1021,p 0x631848e18c4)] ?_
  decide +kernel

theorem step347258 : Forces 13 101 13 [4,1,0,0,9,0,3,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step347259 : Forces 13 101 13 [4,1,12,0,9,0,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step402977 : Forces 13 101 14 [4,1,0,12,9,0,3,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step444310 : Forces 13 101 16 [4,1,13,12,9,0,3,7,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step444311 : Forces 13 101 16 [4,1,13,12,9,15,3,7,0,11,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step444312 : Forces 13 101 16 [4,1,13,12,9,0,3,7,15,11,6,2] [] Required := by
  refine collision 2 5 8 12 34 ?_
  decide +kernel

theorem step431645 : Forces 13 101 15 [4,1,13,12,9,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step444310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444311⟩, True.intro⟩, True.intro⟩, step444312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402978 : Forces 13 101 14 [4,1,13,12,9,0,3,7,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step431645
  decide +kernel

theorem step431646 : Forces 13 101 15 [4,1,0,12,9,13,3,7,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431647 : Forces 13 101 15 [4,1,14,12,9,13,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step431648 : Forces 13 101 15 [4,1,0,12,9,13,3,7,14,11,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step402979 : Forces 13 101 14 [4,1,0,12,9,13,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step431646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402980 : Forces 13 101 14 [4,1,0,12,9,0,3,7,13,11,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step347260 : Forces 13 101 13 [4,1,0,12,9,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step402977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402978⟩, True.intro⟩, True.intro⟩, step402979⟩, True.intro⟩, True.intro⟩, step402980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347261 : Forces 13 101 13 [4,1,0,0,9,12,3,7,0,11,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938b1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347262 : Forces 13 101 13 [4,1,0,0,9,0,3,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step250323 : Forces 13 101 12 [4,1,0,0,9,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step347258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347259⟩, step347260⟩, True.intro⟩, step347261⟩, True.intro⟩, True.intro⟩, step347262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163412 : Forces 13 101 11 [4,1,0,0,9,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step250318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250319⟩, step250320⟩, True.intro⟩, step250321⟩, True.intro⟩, True.intro⟩, step250322⟩, step250323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97496 : Forces 13 101 10 [4,1,0,0,9,0,3,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step163412
  decide +kernel

theorem step97497 : Forces 13 101 10 [4,1,0,0,0,9,3,7,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x1525291648e18c4),(1,p 0x152529162108)] ?_
  decide +kernel

theorem step97498 : Forces 13 101 10 [4,1,0,0,0,0,3,7,9,0,6,2] [] Required := by
  refine priced 10001 [(112,p 0x326292314818a3934d134618828c2),(670,p 0x326292314818a3934cf2c518828c2),(615,p 0x14a5112c91c318818c2),(447,p 0x1648e18c4)] ?_
  decide +kernel

theorem step97499 : Forces 13 101 10 [4,1,0,0,0,0,3,7,0,9,6,2] [] Required := by
  refine priced 9998 [(588,p 0x19312818939344f2c518828c2),(2353,p 0x94a479648e18c4),(1765,p 0x162108)] ?_
  decide +kernel

theorem step47565 : Forces 13 101 9 [4,1,0,0,0,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step97493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97494⟩, step97495⟩, step97496⟩, step97497⟩, True.intro⟩, True.intro⟩, step97498⟩, step97499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20758 : Forces 13 101 8 [4,1,0,0,0,0,3,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47565
  decide +kernel

end Pure13L101
