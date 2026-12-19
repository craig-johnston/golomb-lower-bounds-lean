import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30517 : Forces 13 101 9 [1,0,7,4,0,6,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step30518 : Forces 13 101 9 [1,8,7,4,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step30519 : Forces 13 101 9 [1,0,7,4,8,6,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step30520 : Forces 13 101 9 [1,0,7,4,0,6,8,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e21061e314814a3122082)] ?_
  decide +kernel

theorem step64667 : Forces 13 101 10 [1,0,7,4,0,6,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step64668 : Forces 13 101 10 [1,9,7,4,0,6,0,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step64669 : Forces 13 101 10 [1,0,7,4,9,6,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step119151 : Forces 13 101 11 [1,0,7,4,0,6,9,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119152 : Forces 13 101 11 [1,10,7,4,0,6,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step119153 : Forces 13 101 11 [1,0,7,4,10,6,9,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step119154 : Forces 13 101 11 [1,0,7,4,0,6,9,8,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step119155 : Forces 13 101 11 [1,0,7,4,0,6,9,8,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64670 : Forces 13 101 10 [1,0,7,4,0,6,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119152⟩, True.intro⟩, True.intro⟩, step119153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119154⟩, step119155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64671 : Forces 13 101 10 [1,0,7,4,0,6,0,8,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x19314914a41324e61e314818a3122082),(834,p 0xc96a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step64672 : Forces 13 101 10 [1,0,7,4,0,6,0,8,0,9,2,3] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step30521 : Forces 13 101 9 [1,0,7,4,0,6,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64668⟩, True.intro⟩, True.intro⟩, step64669⟩, True.intro⟩, step64670⟩, True.intro⟩, step64671⟩, step64672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30522 : Forces 13 101 9 [1,0,7,4,0,6,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step30523 : Forces 13 101 9 [1,0,7,4,0,6,0,0,0,8,2,3] [] Required := by
  refine priced 10003 [(185,p 0x195d320e61e394818a3122082),(371,p 0x195d320e61e314818a3122082),(185,p 0x194d120e61e314818a3122082),(926,p 0x194d120e61a314814a3122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step14008 : Forces 13 101 8 [1,0,7,4,0,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30518⟩, True.intro⟩, True.intro⟩, step30519⟩, True.intro⟩, step30520⟩, step30521⟩, step30522⟩, step30523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14009 : Forces 13 101 8 [1,0,0,4,7,6,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(110,p 0x65965724e612728939079a3082),(659,p 0x65965324e610728839069a3082),(660,p 0x194d13c739838a1082),(439,p 0x174d11ce70a1082),(55,p 0x25290a1082)] ?_
  decide +kernel

theorem step30524 : Forces 13 101 9 [1,0,0,4,0,6,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step119156 : Forces 13 101 11 [1,8,0,4,0,6,7,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step119157 : Forces 13 101 11 [1,8,10,4,0,6,7,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0x6594c941c420c3c62902946),(667,p 0x329a6420e21061a2948),(667,p 0x264210)] ?_
  decide +kernel

theorem step189440 : Forces 13 101 12 [1,8,0,4,10,6,7,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189441 : Forces 13 101 12 [1,8,11,4,10,6,7,0,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step189442 : Forces 13 101 12 [1,8,0,4,10,6,7,11,0,0,2,3] [] Required := by
  refine priced 9995 [(235,p 0xcb2625031271693094944a483c618830c2),(941,p 0x196494a04a4e2c418820c2),(353,p 0x6494a418c6)] ?_
  decide +kernel

theorem step277091 : Forces 13 101 13 [1,8,0,4,10,6,7,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277092 : Forces 13 101 13 [1,8,12,4,10,6,7,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step277093 : Forces 13 101 13 [1,8,0,4,10,6,7,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step277094 : Forces 13 101 13 [1,8,0,4,10,6,7,0,11,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189443 : Forces 13 101 12 [1,8,0,4,10,6,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step277091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277093⟩, True.intro⟩, step277094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189444 : Forces 13 101 12 [1,8,0,4,10,6,7,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step119158 : Forces 13 101 11 [1,8,0,4,10,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189442⟩, step189443⟩, step189444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189445 : Forces 13 101 12 [1,8,0,4,0,6,7,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189446 : Forces 13 101 12 [1,8,11,4,0,6,7,10,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step189447 : Forces 13 101 12 [1,8,0,4,11,6,7,10,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step277095 : Forces 13 101 13 [1,8,0,4,0,6,7,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277096 : Forces 13 101 13 [1,8,12,4,0,6,7,10,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step277097 : Forces 13 101 13 [1,8,0,4,12,6,7,10,11,0,2,3] [] Required := by
  refine priced 9998 [(282,p 0x19314918a40c51c628c44718838c2),(141,p 0x19314918a40c51c628c3c618830c2),(281,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step277098 : Forces 13 101 13 [1,8,0,4,0,6,7,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189448 : Forces 13 101 12 [1,8,0,4,0,6,7,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step277095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277096⟩, True.intro⟩, step277097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189449 : Forces 13 101 12 [1,8,0,4,0,6,7,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step119159 : Forces 13 101 11 [1,8,0,4,0,6,7,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189446⟩, True.intro⟩, step189447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189448⟩, step189449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189450 : Forces 13 101 12 [1,8,0,4,0,6,7,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step277099 : Forces 13 101 13 [1,8,11,4,0,6,7,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step277100 : Forces 13 101 13 [1,8,11,4,12,6,7,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step277101 : Forces 13 101 13 [1,8,11,4,0,6,7,12,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step277102 : Forces 13 101 13 [1,8,11,4,0,6,7,0,10,12,2,3] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step189451 : Forces 13 101 12 [1,8,11,4,0,6,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step277099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277100⟩, True.intro⟩, True.intro⟩, step277101⟩, True.intro⟩, step277102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277103 : Forces 13 101 13 [1,8,0,4,11,6,7,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277104 : Forces 13 101 13 [1,8,12,4,11,6,7,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step277105 : Forces 13 101 13 [1,8,0,4,11,6,7,12,10,0,2,3] [] Required := by
  refine priced 9998 [(282,p 0x19314918a40c51c628c44718838c2),(141,p 0x19314918a40c51c628c3c618830c2),(281,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step277106 : Forces 13 101 13 [1,8,0,4,11,6,7,0,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189452 : Forces 13 101 12 [1,8,0,4,11,6,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step277103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277105⟩, True.intro⟩, step277106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277107 : Forces 13 101 13 [1,8,0,4,0,6,7,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277108 : Forces 13 101 13 [1,8,12,4,0,6,7,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step277109 : Forces 13 101 13 [1,8,0,4,12,6,7,11,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step277110 : Forces 13 101 13 [1,8,0,4,0,6,7,11,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step189453 : Forces 13 101 12 [1,8,0,4,0,6,7,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277108⟩, True.intro⟩, step277109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189454 : Forces 13 101 12 [1,8,0,4,0,6,7,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step119160 : Forces 13 101 11 [1,8,0,4,0,6,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189451⟩, True.intro⟩, step189452⟩, True.intro⟩, True.intro⟩, step189453⟩, True.intro⟩, step189454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189455 : Forces 13 101 12 [1,8,0,4,0,6,7,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step189456 : Forces 13 101 12 [1,8,11,4,0,6,7,0,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189457 : Forces 13 101 12 [1,8,0,4,11,6,7,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step410597 : Forces 13 101 15 [1,8,0,4,0,6,7,11,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step410598 : Forces 13 101 15 [1,8,14,4,0,6,7,11,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step410599 : Forces 13 101 15 [1,8,0,4,14,6,7,11,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step410600 : Forces 13 101 15 [1,8,0,4,0,6,7,11,14,10,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step362059 : Forces 13 101 14 [1,8,0,4,0,6,7,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step410597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410598⟩, True.intro⟩, step410599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277111 : Forces 13 101 13 [1,8,0,4,0,6,7,11,0,10,2,3] [] Required := by
  refine advance 5 7 ?_ step362059
  decide +kernel

theorem step189458 : Forces 13 101 12 [1,8,0,4,0,6,7,11,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277111
  decide +kernel

theorem step410601 : Forces 13 101 15 [1,8,0,4,0,6,7,0,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step410602 : Forces 13 101 15 [1,8,14,4,0,6,7,0,11,10,2,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step410603 : Forces 13 101 15 [1,8,0,4,14,6,7,0,11,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x4c841c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step410604 : Forces 13 101 15 [1,8,0,4,0,6,7,14,11,10,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step362060 : Forces 13 101 14 [1,8,0,4,0,6,7,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step410601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410602⟩, True.intro⟩, step410603⟩, True.intro⟩, True.intro⟩, step410604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277112 : Forces 13 101 13 [1,8,0,4,0,6,7,0,11,10,2,3] [] Required := by
  refine advance 5 7 ?_ step362060
  decide +kernel

theorem step189459 : Forces 13 101 12 [1,8,0,4,0,6,7,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277112
  decide +kernel

theorem step119161 : Forces 13 101 11 [1,8,0,4,0,6,7,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step189455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189456⟩, True.intro⟩, step189457⟩, True.intro⟩, True.intro⟩, step189458⟩, step189459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64673 : Forces 13 101 10 [1,8,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119157⟩, True.intro⟩, step119158⟩, True.intro⟩, True.intro⟩, step119159⟩, step119160⟩, step119161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30525 : Forces 13 101 9 [1,8,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64673
  decide +kernel

theorem step64674 : Forces 13 101 10 [1,0,8,4,0,6,7,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step64675 : Forces 13 101 10 [1,9,8,4,0,6,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step64676 : Forces 13 101 10 [1,0,8,4,9,6,7,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step119162 : Forces 13 101 11 [1,0,8,4,0,6,7,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119163 : Forces 13 101 11 [1,10,8,4,0,6,7,9,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step119164 : Forces 13 101 11 [1,0,8,4,10,6,7,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step119165 : Forces 13 101 11 [1,0,8,4,0,6,7,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step119166 : Forces 13 101 11 [1,0,8,4,0,6,7,9,0,10,2,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step64677 : Forces 13 101 10 [1,0,8,4,0,6,7,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119163⟩, True.intro⟩, True.intro⟩, step119164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119165⟩, step119166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64678 : Forces 13 101 10 [1,0,8,4,0,6,7,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step64679 : Forces 13 101 10 [1,0,8,4,0,6,7,0,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0xcaa4a0e21061e314818a3122082),(1,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step30526 : Forces 13 101 9 [1,0,8,4,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64675⟩, True.intro⟩, True.intro⟩, step64676⟩, True.intro⟩, True.intro⟩, step64677⟩, step64678⟩, step64679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30527 : Forces 13 101 9 [1,0,0,4,8,6,7,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step64680 : Forces 13 101 10 [1,0,0,4,0,6,7,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step189460 : Forces 13 101 12 [1,9,0,4,0,6,7,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189461 : Forces 13 101 12 [1,9,11,4,0,6,7,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step189462 : Forces 13 101 12 [1,9,0,4,11,6,7,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step277113 : Forces 13 101 13 [1,9,0,4,0,6,7,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277114 : Forces 13 101 13 [1,9,12,4,0,6,7,8,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step277115 : Forces 13 101 13 [1,9,0,4,12,6,7,8,11,0,2,3] [] Required := by
  refine priced 9998 [(282,p 0x19314918a40c51c628c44718838c2),(141,p 0x19314918a40c51c628c3c618830c2),(281,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step277116 : Forces 13 101 13 [1,9,0,4,0,6,7,8,11,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x22394834418820c2),(1,p 0x529418c6),(1,p 0x18c6)] ?_
  decide +kernel

theorem step189463 : Forces 13 101 12 [1,9,0,4,0,6,7,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step277113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277114⟩, True.intro⟩, step277115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189464 : Forces 13 101 12 [1,9,0,4,0,6,7,8,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step119167 : Forces 13 101 11 [1,9,0,4,0,6,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step189460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189461⟩, True.intro⟩, step189462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189463⟩, step189464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64681 : Forces 13 101 10 [1,9,0,4,0,6,7,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119167
  decide +kernel

theorem step64682 : Forces 13 101 10 [1,0,9,4,0,6,7,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step64683 : Forces 13 101 10 [1,0,0,4,9,6,7,8,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step64684 : Forces 13 101 10 [1,0,0,4,0,6,7,8,9,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x64c52452903c72905922082)] ?_
  decide +kernel

theorem step64685 : Forces 13 101 10 [1,0,0,4,0,6,7,8,0,9,2,3] [] Required := by
  refine priced 10005 [(556,p 0xc98940b49c4a4c4482906922082),(1111,p 0x4a522c529048a1082),(1111,p 0x12948529448a1082),(1111,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step30528 : Forces 13 101 9 [1,0,0,4,0,6,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64681⟩, step64682⟩, True.intro⟩, step64683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64684⟩, step64685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30529 : Forces 13 101 9 [1,0,0,4,0,6,7,0,8,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step30530 : Forces 13 101 9 [1,0,0,4,0,6,7,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step14010 : Forces 13 101 8 [1,0,0,4,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30525⟩, step30526⟩, True.intro⟩, step30527⟩, True.intro⟩, True.intro⟩, step30528⟩, step30529⟩, step30530⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
