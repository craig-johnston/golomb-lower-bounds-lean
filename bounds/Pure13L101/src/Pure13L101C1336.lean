import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81011 : Forces 13 101 10 [1,0,0,7,0,5,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step219417 : Forces 13 101 12 [1,9,0,7,0,5,3,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step312483 : Forces 13 101 13 [1,9,11,7,0,5,3,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step312484 : Forces 13 101 13 [1,9,11,7,12,5,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step312485 : Forces 13 101 13 [1,9,11,7,0,5,3,12,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step312486 : Forces 13 101 13 [1,9,11,7,0,5,3,0,12,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step312487 : Forces 13 101 13 [1,9,11,7,0,5,3,0,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step219418 : Forces 13 101 12 [1,9,11,7,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step312483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312484⟩, True.intro⟩, True.intro⟩, step312485⟩, step312486⟩, step312487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219419 : Forces 13 101 12 [1,9,0,7,11,5,3,0,0,0,4,2] [] Required := by
  refine priced 10006 [(225,p 0x19659310718830a4144a083c718838c2),(899,p 0x6594c941c420c24418820c2),(299,p 0x65344841c420c24318818c2),(38,p 0xca6890838841818c6)] ?_
  decide +kernel

theorem step312488 : Forces 13 101 13 [1,9,0,7,0,5,3,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step312489 : Forces 13 101 13 [1,9,12,7,0,5,3,11,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step312490 : Forces 13 101 13 [1,9,0,7,12,5,3,11,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step312491 : Forces 13 101 13 [1,9,0,7,0,5,3,11,12,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step383389 : Forces 13 101 14 [1,9,0,7,0,5,3,11,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step440037 : Forces 13 101 16 [1,9,13,7,0,5,3,11,0,12,4,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step440038 : Forces 13 101 16 [1,9,13,7,15,5,3,11,0,12,4,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step440039 : Forces 13 101 16 [1,9,13,7,0,5,3,11,15,12,4,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step421713 : Forces 13 101 15 [1,9,13,7,0,5,3,11,0,12,4,2] [] Required := by
  refine splitGap ?_ step440037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383390 : Forces 13 101 14 [1,9,13,7,0,5,3,11,0,12,4,2] [] Required := by
  refine advance 6 8 ?_ step421713
  decide +kernel

theorem step383391 : Forces 13 101 14 [1,9,0,7,13,5,3,11,0,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step440040 : Forces 13 101 16 [1,9,0,7,0,5,3,11,13,12,4,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step440041 : Forces 13 101 16 [1,9,15,7,0,5,3,11,13,12,4,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step440042 : Forces 13 101 16 [1,9,0,7,15,5,3,11,13,12,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step421714 : Forces 13 101 15 [1,9,0,7,0,5,3,11,13,12,4,2] [] Required := by
  refine splitGap ?_ step440040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440041⟩, True.intro⟩, step440042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383392 : Forces 13 101 14 [1,9,0,7,0,5,3,11,13,12,4,2] [] Required := by
  refine advance 6 8 ?_ step421714
  decide +kernel

theorem step312492 : Forces 13 101 13 [1,9,0,7,0,5,3,11,0,12,4,2] [] Required := by
  refine splitGap ?_ step383389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383390⟩, True.intro⟩, step383391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219420 : Forces 13 101 12 [1,9,0,7,0,5,3,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step312488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312489⟩, True.intro⟩, step312490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312491⟩, step312492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219421 : Forces 13 101 12 [1,9,0,7,0,5,3,0,11,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step312493 : Forces 13 101 13 [1,9,0,7,0,5,3,0,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step383393 : Forces 13 101 14 [1,9,12,7,0,5,3,0,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step383394 : Forces 13 101 14 [1,9,12,7,13,5,3,0,0,11,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step383395 : Forces 13 101 14 [1,9,12,7,0,5,3,13,0,11,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step383396 : Forces 13 101 14 [1,9,12,7,0,5,3,0,13,11,4,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step312494 : Forces 13 101 13 [1,9,12,7,0,5,3,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step383393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383394⟩, True.intro⟩, True.intro⟩, step383395⟩, step383396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312495 : Forces 13 101 13 [1,9,0,7,12,5,3,0,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step312496 : Forces 13 101 13 [1,9,0,7,0,5,3,12,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step312497 : Forces 13 101 13 [1,9,0,7,0,5,3,0,12,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step219422 : Forces 13 101 12 [1,9,0,7,0,5,3,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step312493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312494⟩, True.intro⟩, step312495⟩, True.intro⟩, True.intro⟩, step312496⟩, step312497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141620 : Forces 13 101 11 [1,9,0,7,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step219417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219418⟩, True.intro⟩, step219419⟩, True.intro⟩, True.intro⟩, step219420⟩, step219421⟩, step219422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81012 : Forces 13 101 10 [1,9,0,7,0,5,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141620
  decide +kernel

theorem step141621 : Forces 13 101 11 [1,0,9,7,0,5,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step312498 : Forces 13 101 13 [1,10,9,7,0,5,3,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step312499 : Forces 13 101 13 [1,10,9,7,12,5,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step312500 : Forces 13 101 13 [1,10,9,7,0,5,3,12,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step312501 : Forces 13 101 13 [1,10,9,7,0,5,3,0,12,0,4,2] [] Required := by
  refine priced 10000 [(870,p 0x3262924c941c4a0c3c72902946),(434,p 0x193149264a0e25061e3148),(435,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step312502 : Forces 13 101 13 [1,10,9,7,0,5,3,0,0,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step219423 : Forces 13 101 12 [1,10,9,7,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step312498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312499⟩, True.intro⟩, True.intro⟩, step312500⟩, step312501⟩, step312502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141622 : Forces 13 101 11 [1,10,9,7,0,5,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219423
  decide +kernel

theorem step141623 : Forces 13 101 11 [1,0,9,7,10,5,3,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step219424 : Forces 13 101 12 [1,0,9,7,0,5,3,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step421715 : Forces 13 101 15 [1,11,9,7,0,5,3,10,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step421716 : Forces 13 101 15 [1,11,9,7,14,5,3,10,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step421717 : Forces 13 101 15 [1,11,9,7,0,5,3,10,14,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step421718 : Forces 13 101 15 [1,11,9,7,0,5,3,10,0,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step383397 : Forces 13 101 14 [1,11,9,7,0,5,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step421715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421717⟩, step421718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312503 : Forces 13 101 13 [1,11,9,7,0,5,3,10,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step383397
  decide +kernel

theorem step219425 : Forces 13 101 12 [1,11,9,7,0,5,3,10,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step312503
  decide +kernel

theorem step219426 : Forces 13 101 12 [1,0,9,7,11,5,3,10,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step219427 : Forces 13 101 12 [1,0,9,7,0,5,3,10,11,0,4,2] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e314626494820a31e3882),(313,p 0x1931491e314818a3122082),(833,p 0xc98a48f18a4122082),(312,p 0xc96a48f18a4122082)] ?_
  decide +kernel

theorem step219428 : Forces 13 101 12 [1,0,9,7,0,5,3,10,0,11,4,2] [] Required := by
  refine priced 10006 [(385,p 0x64c4a0624e31262241481ca3122082),(2884,p 0x4a5218a50a1082),(962,p 0x25290a1082)] ?_
  decide +kernel

theorem step141624 : Forces 13 101 11 [1,0,9,7,0,5,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step219424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219425⟩, True.intro⟩, True.intro⟩, step219426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219427⟩, step219428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141625 : Forces 13 101 11 [1,0,9,7,0,5,3,0,10,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step141626 : Forces 13 101 11 [1,0,9,7,0,5,3,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step81013 : Forces 13 101 10 [1,0,9,7,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141622⟩, True.intro⟩, True.intro⟩, step141623⟩, True.intro⟩, True.intro⟩, step141624⟩, step141625⟩, step141626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81014 : Forces 13 101 10 [1,0,0,7,9,5,3,0,0,0,4,2] [] Required := by
  refine priced 10002 [(161,p 0x32cb2620e310614828941089e3882),(96,p 0x32ca64a0e25061082884107922082),(997,p 0xcb299283884184922082),(289,p 0xca6890838841848a1082)] ?_
  decide +kernel

theorem step81015 : Forces 13 101 10 [1,0,0,7,0,5,3,9,0,0,4,2] [] Required := by
  refine priced 10007 [(444,p 0x32c98940c49c624c4c829089e3882),(112,p 0x32c98940c49c624c4c82907962882),(555,p 0x5494a438a1082),(1111,p 0xa52838a1082)] ?_
  decide +kernel

theorem step81016 : Forces 13 101 10 [1,0,0,7,0,5,3,0,9,0,4,2] [] Required := by
  refine priced 9999 [(385,p 0x32629254941c4a0c4472906922082),(384,p 0x32629254941c4a0c3c72904922082),(385,p 0x3262924c941c4a0c3c72904922082),(384,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step141627 : Forces 13 101 11 [1,0,0,7,0,5,3,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step141628 : Forces 13 101 11 [1,10,0,7,0,5,3,0,0,9,4,2] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e394824418820c2),(1428,p 0x26890838529418c6)] ?_
  decide +kernel

theorem step219429 : Forces 13 101 12 [1,0,10,7,0,5,3,0,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step219430 : Forces 13 101 12 [1,11,10,7,0,5,3,0,0,9,4,2] [] Required := by
  refine priced 10002 [(714,p 0x194c941c420c3c72902946),(715,p 0xca64a0e21061e3148),(1428,p 0x1344841c294a)] ?_
  decide +kernel

theorem step219431 : Forces 13 101 12 [1,0,10,7,11,5,3,0,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c2105162882),(1,p 0xca64a0e2106122082),(1,p 0x4d321070e1882)] ?_
  decide +kernel

theorem step219432 : Forces 13 101 12 [1,0,10,7,0,5,3,11,0,9,4,2] [] Required := by
  refine priced 10006 [(385,p 0x64c4a0624e31262241481ca3122082),(2884,p 0x4a5218a50a1082),(962,p 0x25290a1082)] ?_
  decide +kernel

theorem step219433 : Forces 13 101 12 [1,0,10,7,0,5,3,0,11,9,4,2] [] Required := by
  refine priced 4998 [(104,p 0x32620e31062641481ca31e3882),(625,p 0x13250710830f18a4122082)] ?_
  decide +kernel

theorem step141629 : Forces 13 101 11 [1,0,10,7,0,5,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step219429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219430⟩, True.intro⟩, True.intro⟩, step219431⟩, True.intro⟩, True.intro⟩, step219432⟩, step219433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141630 : Forces 13 101 11 [1,0,0,7,10,5,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step141631 : Forces 13 101 11 [1,0,0,7,0,5,3,10,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step141632 : Forces 13 101 11 [1,0,0,7,0,5,3,0,10,9,4,2] [] Required := by
  refine priced 10000 [(455,p 0x54941c4a0c3c72904922082),(454,p 0x4c941c420c3c72904922082),(455,p 0x4c941c420c3c62904922082),(454,p 0x4c941c420c3c629048e1882)] ?_
  decide +kernel

theorem step81017 : Forces 13 101 10 [1,0,0,7,0,5,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step141627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141628⟩, step141629⟩, True.intro⟩, step141630⟩, True.intro⟩, True.intro⟩, step141631⟩, step141632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38660 : Forces 13 101 9 [1,0,0,7,0,5,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step81011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81012⟩, step81013⟩, True.intro⟩, step81014⟩, True.intro⟩, True.intro⟩, step81015⟩, step81016⟩, step81017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17373 : Forces 13 101 8 [1,0,0,7,0,5,3,0,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step38660
  decide +kernel

theorem step17374 : Forces 13 101 8 [1,0,0,0,7,5,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x65964c41c520c25052279e3882),(1029,p 0x6594c941c420c21051e58e1882),(148,p 0x194d321071638e1882),(441,p 0x194d121071638e1882),(147,p 0x55321081238a1082),(735,p 0x94a438a1082)] ?_
  decide +kernel

theorem step17375 : Forces 13 101 8 [1,0,0,0,0,5,3,7,0,0,4,2] [] Required := by
  refine priced 10007 [(455,p 0x659312818938c4989a289a3082),(757,p 0x194c94a069248e1882),(152,p 0x194c94a069238a1082),(454,p 0x5494a459238a1082),(606,p 0x10840a1082)] ?_
  decide +kernel

theorem step81018 : Forces 13 101 10 [1,0,0,0,0,5,3,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step219434 : Forces 13 101 12 [1,9,0,0,0,5,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step312504 : Forces 13 101 13 [1,9,11,0,0,5,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step312505 : Forces 13 101 13 [1,9,11,12,0,5,3,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step312506 : Forces 13 101 13 [1,9,11,0,12,5,3,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step312507 : Forces 13 101 13 [1,9,11,0,0,5,3,12,7,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step312508 : Forces 13 101 13 [1,9,11,0,0,5,3,0,7,12,4,2] [] Required := by
  refine priced 5 [(1,p 0x992838841879a2106)] ?_
  decide +kernel

theorem step219435 : Forces 13 101 12 [1,9,11,0,0,5,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312505⟩, step312506⟩, True.intro⟩, True.intro⟩, step312507⟩, True.intro⟩, step312508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219436 : Forces 13 101 12 [1,9,0,11,0,5,3,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step312509 : Forces 13 101 13 [1,9,0,0,11,5,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step383398 : Forces 13 101 14 [1,9,12,0,11,5,3,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421719 : Forces 13 101 15 [1,9,12,13,11,5,3,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421720 : Forces 13 101 15 [1,9,12,13,11,5,3,14,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step421721 : Forces 13 101 15 [1,9,12,13,11,5,3,0,7,14,4,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step383399 : Forces 13 101 14 [1,9,12,13,11,5,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step421719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421720⟩, True.intro⟩, step421721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383400 : Forces 13 101 14 [1,9,12,0,11,5,3,13,7,0,4,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step383401 : Forces 13 101 14 [1,9,12,0,11,5,3,0,7,13,4,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step312510 : Forces 13 101 13 [1,9,12,0,11,5,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step383398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383400⟩, True.intro⟩, step383401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312511 : Forces 13 101 13 [1,9,0,12,11,5,3,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c24318818c2)] ?_
  decide +kernel

theorem step312512 : Forces 13 101 13 [1,9,0,0,11,5,3,12,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step312513 : Forces 13 101 13 [1,9,0,0,11,5,3,0,7,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step219437 : Forces 13 101 12 [1,9,0,0,11,5,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312510⟩, step312511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312512⟩, True.intro⟩, step312513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219438 : Forces 13 101 12 [1,9,0,0,0,5,3,11,7,0,4,2] [] Required := by
  refine priced 10000 [(122,p 0x19314918a40c51c628c55344718838c2),(366,p 0x32629244f24418820c2),(610,p 0x3262923cd24418820c2),(365,p 0x3262923cd24318818c2)] ?_
  decide +kernel

theorem step219439 : Forces 13 101 12 [1,9,0,0,0,5,3,0,7,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cb24318818c2),(1,p 0x842069218c6)] ?_
  decide +kernel

theorem step141633 : Forces 13 101 11 [1,9,0,0,0,5,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219435⟩, step219436⟩, step219437⟩, True.intro⟩, True.intro⟩, step219438⟩, True.intro⟩, step219439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81019 : Forces 13 101 10 [1,9,0,0,0,5,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141633
  decide +kernel

theorem step141634 : Forces 13 101 11 [1,0,9,0,0,5,3,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step312514 : Forces 13 101 13 [1,10,9,0,0,5,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step312515 : Forces 13 101 13 [1,10,9,12,0,5,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c72902946),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step312516 : Forces 13 101 13 [1,10,9,0,12,5,3,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step312517 : Forces 13 101 13 [1,10,9,0,0,5,3,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step312518 : Forces 13 101 13 [1,10,9,0,0,5,3,0,7,12,4,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step219440 : Forces 13 101 12 [1,10,9,0,0,5,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312515⟩, step312516⟩, True.intro⟩, True.intro⟩, step312517⟩, True.intro⟩, step312518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141635 : Forces 13 101 11 [1,10,9,0,0,5,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219440
  decide +kernel

theorem step141636 : Forces 13 101 11 [1,0,9,10,0,5,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step141637 : Forces 13 101 11 [1,0,9,0,10,5,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e250610828f1483122082),(834,p 0xc98a493250710830d10830e1882)] ?_
  decide +kernel

theorem step141638 : Forces 13 101 11 [1,0,9,0,0,5,3,10,7,0,4,2] [] Required := by
  refine priced 10006 [(132,p 0x19314918a40c51c628c55320831e3882),(394,p 0x32629244d1083122082),(658,p 0x3262923cd1083122082),(395,p 0x3252923cb10830e1882)] ?_
  decide +kernel

theorem step141639 : Forces 13 101 11 [1,0,9,0,0,5,3,0,7,10,4,2] [] Required := by
  refine priced 10004 [(88,p 0x64c41c620c4cf1c83162882),(965,p 0x4c941c420c3cd1083122082),(175,p 0x4c941c420c3cd10830e1882),(526,p 0x4c841c420c3cd10830e1882),(176,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step81020 : Forces 13 101 10 [1,0,9,0,0,5,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step141634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141635⟩, True.intro⟩, step141636⟩, step141637⟩, True.intro⟩, True.intro⟩, step141638⟩, True.intro⟩, step141639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81021 : Forces 13 101 10 [1,0,0,9,0,5,3,0,7,0,4,2] [] Required := by
  refine priced 9999 [(385,p 0x32629254941c4a0c4472906922082),(384,p 0x32629254941c4a0c3c72904922082),(385,p 0x3262924c941c4a0c3c72904922082),(384,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step81022 : Forces 13 101 10 [1,0,0,0,9,5,3,0,7,0,4,2] [] Required := by
  refine priced 9998 [(192,p 0x32629264c41c620c29052689e3882),(193,p 0x193149264a0e25061e5922082),(961,p 0x193149264a0e21061e48e1882),(1346,p 0x38a1082)] ?_
  decide +kernel

theorem step81023 : Forces 13 101 10 [1,0,0,0,0,5,3,9,7,0,4,2] [] Required := by
  refine priced 10006 [(132,p 0x326292314818a38c518ca699e3882),(263,p 0x64c52489a4922082),(789,p 0x64c52479a4922082),(263,p 0x64b52479a48e1882)] ?_
  decide +kernel

theorem step81024 : Forces 13 101 10 [1,0,0,0,0,5,3,0,7,9,4,2] [] Required := by
  refine priced 10005 [(152,p 0xc98838b41899e7922082),(909,p 0x992838841879a4922082),(757,p 0x990838841879a48e1882)] ?_
  decide +kernel

theorem step38661 : Forces 13 101 9 [1,0,0,0,0,5,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step81018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81019⟩, step81020⟩, step81021⟩, step81022⟩, True.intro⟩, True.intro⟩, step81023⟩, True.intro⟩, step81024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17376 : Forces 13 101 8 [1,0,0,0,0,5,3,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step38661
  decide +kernel

theorem step17377 : Forces 13 101 8 [1,0,0,0,0,5,3,0,0,7,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x32990838841879a48e1882),(1666,p 0x1344841c59238a1082),(1667,p 0x1218c6)] ?_
  decide +kernel

theorem step17378 : Forces 13 101 8 [1,0,0,0,0,0,3,5,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2625025272689e5962882),(1,p 0xcb24a5025272279a4922082),(1,p 0x65325281e69638e1882)] ?_
  decide +kernel

theorem step17379 : Forces 13 101 8 [1,7,0,0,0,0,3,5,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

end Pure13L101
