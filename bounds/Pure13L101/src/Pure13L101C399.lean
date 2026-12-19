import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step59429 : Forces 13 101 10 [1,5,0,0,0,0,2,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step59430 : Forces 13 101 10 [1,5,9,0,0,0,2,8,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x5494a47962108),(1,p 0x152529162108)] ?_
  decide +kernel

theorem step179497 : Forces 13 101 12 [1,5,0,9,0,0,2,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step267418 : Forces 13 101 13 [1,5,11,9,0,0,2,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step357064 : Forces 13 101 14 [1,5,11,9,12,0,2,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357065 : Forces 13 101 14 [1,5,11,9,12,13,2,8,0,0,4,3] [] Required := by
  refine collision 1 4 4 6 25 ?_
  decide +kernel

theorem step357066 : Forces 13 101 14 [1,5,11,9,12,0,2,8,13,0,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step357067 : Forces 13 101 14 [1,5,11,9,12,0,2,8,0,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267419 : Forces 13 101 13 [1,5,11,9,12,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step357064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357065⟩, True.intro⟩, True.intro⟩, step357066⟩, step357067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267420 : Forces 13 101 13 [1,5,11,9,0,12,2,8,0,0,4,3] [] Required := by
  refine priced 8 [(1,p 0xcae4a5025271e2948),(1,p 0xca64a5025271e2948)] ?_
  decide +kernel

theorem step267421 : Forces 13 101 13 [1,5,11,9,0,0,2,8,12,0,4,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step267422 : Forces 13 101 13 [1,5,11,9,0,0,2,8,0,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step179498 : Forces 13 101 12 [1,5,11,9,0,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step267418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267419⟩, step267420⟩, True.intro⟩, True.intro⟩, step267421⟩, step267422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267423 : Forces 13 101 13 [1,5,0,9,11,0,2,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357068 : Forces 13 101 14 [1,5,12,9,11,0,2,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357069 : Forces 13 101 14 [1,5,12,9,11,13,2,8,0,0,4,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step357070 : Forces 13 101 14 [1,5,12,9,11,0,2,8,13,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step357071 : Forces 13 101 14 [1,5,12,9,11,0,2,8,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267424 : Forces 13 101 13 [1,5,12,9,11,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step357068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357069⟩, True.intro⟩, True.intro⟩, step357070⟩, step357071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357072 : Forces 13 101 14 [1,5,0,9,11,12,2,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357073 : Forces 13 101 14 [1,5,13,9,11,12,2,8,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step357074 : Forces 13 101 14 [1,5,0,9,11,12,2,8,13,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step357075 : Forces 13 101 14 [1,5,0,9,11,12,2,8,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267425 : Forces 13 101 13 [1,5,0,9,11,12,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step357072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357074⟩, step357075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267426 : Forces 13 101 13 [1,5,0,9,11,0,2,8,12,0,4,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step357076 : Forces 13 101 14 [1,5,0,9,11,0,2,8,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357077 : Forces 13 101 14 [1,5,13,9,11,0,2,8,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step407940 : Forces 13 101 15 [1,5,0,9,11,13,2,8,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step407941 : Forces 13 101 15 [1,5,14,9,11,13,2,8,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step407942 : Forces 13 101 15 [1,5,0,9,11,13,2,8,14,12,4,3] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step357078 : Forces 13 101 14 [1,5,0,9,11,13,2,8,0,12,4,3] [] Required := by
  refine splitGap ?_ step407940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357079 : Forces 13 101 14 [1,5,0,9,11,0,2,8,13,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step267427 : Forces 13 101 13 [1,5,0,9,11,0,2,8,0,12,4,3] [] Required := by
  refine splitGap ?_ step357076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357077⟩, True.intro⟩, True.intro⟩, step357078⟩, True.intro⟩, True.intro⟩, step357079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179499 : Forces 13 101 12 [1,5,0,9,11,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step267423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267424⟩, True.intro⟩, True.intro⟩, step267425⟩, True.intro⟩, True.intro⟩, step267426⟩, step267427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267428 : Forces 13 101 13 [1,5,0,9,0,11,2,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step267429 : Forces 13 101 13 [1,5,12,9,0,11,2,8,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step267430 : Forces 13 101 13 [1,5,0,9,12,11,2,8,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407943 : Forces 13 101 15 [1,5,0,9,0,11,2,8,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407944 : Forces 13 101 15 [1,5,14,9,0,11,2,8,12,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step433781 : Forces 13 101 16 [1,5,0,9,14,11,2,8,12,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433782 : Forces 13 101 16 [1,5,15,9,14,11,2,8,12,0,4,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step433783 : Forces 13 101 16 [1,5,0,9,14,11,2,8,12,15,4,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step407945 : Forces 13 101 15 [1,5,0,9,14,11,2,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step433781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407946 : Forces 13 101 15 [1,5,0,9,0,11,2,8,12,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step357080 : Forces 13 101 14 [1,5,0,9,0,11,2,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step407943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407944⟩, True.intro⟩, step407945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267431 : Forces 13 101 13 [1,5,0,9,0,11,2,8,12,0,4,3] [] Required := by
  refine advance 5 7 ?_ step357080
  decide +kernel

theorem step267432 : Forces 13 101 13 [1,5,0,9,0,11,2,8,0,12,4,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step179500 : Forces 13 101 12 [1,5,0,9,0,11,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step267428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267429⟩, True.intro⟩, step267430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267431⟩, step267432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267433 : Forces 13 101 13 [1,5,0,9,0,0,2,8,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step267434 : Forces 13 101 13 [1,5,12,9,0,0,2,8,11,0,4,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step267435 : Forces 13 101 13 [1,5,0,9,12,0,2,8,11,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step357081 : Forces 13 101 14 [1,5,0,9,0,12,2,8,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357082 : Forces 13 101 14 [1,5,13,9,0,12,2,8,11,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step357083 : Forces 13 101 14 [1,5,0,9,13,12,2,8,11,0,4,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step357084 : Forces 13 101 14 [1,5,0,9,0,12,2,8,11,13,4,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step267436 : Forces 13 101 13 [1,5,0,9,0,12,2,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step357081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357082⟩, True.intro⟩, step357083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267437 : Forces 13 101 13 [1,5,0,9,0,0,2,8,11,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step179501 : Forces 13 101 12 [1,5,0,9,0,0,2,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step267433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267434⟩, True.intro⟩, step267435⟩, step267436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267438 : Forces 13 101 13 [1,5,0,9,0,0,2,8,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step267439 : Forces 13 101 13 [1,5,12,9,0,0,2,8,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357085 : Forces 13 101 14 [1,5,0,9,12,0,2,8,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357086 : Forces 13 101 14 [1,5,13,9,12,0,2,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357087 : Forces 13 101 14 [1,5,0,9,12,13,2,8,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step357088 : Forces 13 101 14 [1,5,0,9,12,0,2,8,13,11,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step267440 : Forces 13 101 13 [1,5,0,9,12,0,2,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step357085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357086⟩, True.intro⟩, True.intro⟩, step357087⟩, True.intro⟩, True.intro⟩, step357088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267441 : Forces 13 101 13 [1,5,0,9,0,12,2,8,0,11,4,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step267442 : Forces 13 101 13 [1,5,0,9,0,0,2,8,12,11,4,3] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step179502 : Forces 13 101 12 [1,5,0,9,0,0,2,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step267438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267439⟩, True.intro⟩, step267440⟩, step267441⟩, True.intro⟩, True.intro⟩, step267442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111851 : Forces 13 101 11 [1,5,0,9,0,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step179497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179498⟩, True.intro⟩, step179499⟩, step179500⟩, True.intro⟩, True.intro⟩, step179501⟩, step179502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59431 : Forces 13 101 10 [1,5,0,9,0,0,2,8,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step111851
  decide +kernel

theorem step179503 : Forces 13 101 12 [1,5,0,0,9,0,2,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267443 : Forces 13 101 13 [1,5,11,0,9,0,2,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step357089 : Forces 13 101 14 [1,5,11,12,9,0,2,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357090 : Forces 13 101 14 [1,5,11,12,9,13,2,8,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357091 : Forces 13 101 14 [1,5,11,12,9,0,2,8,13,0,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step357092 : Forces 13 101 14 [1,5,11,12,9,0,2,8,0,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step267444 : Forces 13 101 13 [1,5,11,12,9,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step357089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357090⟩, True.intro⟩, True.intro⟩, step357091⟩, step357092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267445 : Forces 13 101 13 [1,5,11,0,9,12,2,8,0,0,4,3] [] Required := by
  refine priced 5 [(1,p 0xca64a502527162106),(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step357093 : Forces 13 101 14 [1,5,11,0,9,0,2,8,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step357094 : Forces 13 101 14 [1,5,11,13,9,0,2,8,12,0,4,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step357095 : Forces 13 101 14 [1,5,11,0,9,13,2,8,12,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step357096 : Forces 13 101 14 [1,5,11,0,9,0,2,8,12,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step267446 : Forces 13 101 13 [1,5,11,0,9,0,2,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step357093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357094⟩, True.intro⟩, step357095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267447 : Forces 13 101 13 [1,5,11,0,9,0,2,8,0,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step179504 : Forces 13 101 12 [1,5,11,0,9,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step267443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267444⟩, True.intro⟩, step267445⟩, True.intro⟩, True.intro⟩, step267446⟩, step267447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267448 : Forces 13 101 13 [1,5,0,11,9,0,2,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357097 : Forces 13 101 14 [1,5,12,11,9,0,2,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357098 : Forces 13 101 14 [1,5,12,11,9,13,2,8,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357099 : Forces 13 101 14 [1,5,12,11,9,0,2,8,13,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step357100 : Forces 13 101 14 [1,5,12,11,9,0,2,8,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267449 : Forces 13 101 13 [1,5,12,11,9,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step357097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357098⟩, True.intro⟩, True.intro⟩, step357099⟩, step357100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357101 : Forces 13 101 14 [1,5,0,11,9,12,2,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357102 : Forces 13 101 14 [1,5,13,11,9,12,2,8,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x194c94a04a4e)] ?_
  decide +kernel

theorem step357103 : Forces 13 101 14 [1,5,0,11,9,12,2,8,13,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step357104 : Forces 13 101 14 [1,5,0,11,9,12,2,8,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267450 : Forces 13 101 13 [1,5,0,11,9,12,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step357101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357103⟩, step357104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267451 : Forces 13 101 13 [1,5,0,11,9,0,2,8,12,0,4,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step357105 : Forces 13 101 14 [1,5,0,11,9,0,2,8,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357106 : Forces 13 101 14 [1,5,13,11,9,0,2,8,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step407947 : Forces 13 101 15 [1,5,0,11,9,13,2,8,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step407948 : Forces 13 101 15 [1,5,14,11,9,13,2,8,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step407949 : Forces 13 101 15 [1,5,0,11,9,13,2,8,14,12,4,3] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step357107 : Forces 13 101 14 [1,5,0,11,9,13,2,8,0,12,4,3] [] Required := by
  refine splitGap ?_ step407947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357108 : Forces 13 101 14 [1,5,0,11,9,0,2,8,13,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step267452 : Forces 13 101 13 [1,5,0,11,9,0,2,8,0,12,4,3] [] Required := by
  refine splitGap ?_ step357105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357106⟩, True.intro⟩, True.intro⟩, step357107⟩, True.intro⟩, True.intro⟩, step357108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179505 : Forces 13 101 12 [1,5,0,11,9,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step267448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267449⟩, True.intro⟩, True.intro⟩, step267450⟩, True.intro⟩, True.intro⟩, step267451⟩, step267452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179506 : Forces 13 101 12 [1,5,0,0,9,11,2,8,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step267453 : Forces 13 101 13 [1,5,0,0,9,0,2,8,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step357109 : Forces 13 101 14 [1,5,12,0,9,0,2,8,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407950 : Forces 13 101 15 [1,5,12,13,9,0,2,8,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407951 : Forces 13 101 15 [1,5,12,13,9,14,2,8,11,0,4,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step407952 : Forces 13 101 15 [1,5,12,13,9,0,2,8,11,14,4,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step357110 : Forces 13 101 14 [1,5,12,13,9,0,2,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step407950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407953 : Forces 13 101 15 [1,5,12,0,9,13,2,8,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407954 : Forces 13 101 15 [1,5,12,14,9,13,2,8,11,0,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step407955 : Forces 13 101 15 [1,5,12,0,9,13,2,8,11,14,4,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step357111 : Forces 13 101 14 [1,5,12,0,9,13,2,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step407953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357112 : Forces 13 101 14 [1,5,12,0,9,0,2,8,11,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step267454 : Forces 13 101 13 [1,5,12,0,9,0,2,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step357109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357110⟩, True.intro⟩, step357111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267455 : Forces 13 101 13 [1,5,0,12,9,0,2,8,11,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step267456 : Forces 13 101 13 [1,5,0,0,9,12,2,8,11,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step267457 : Forces 13 101 13 [1,5,0,0,9,0,2,8,11,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step179507 : Forces 13 101 12 [1,5,0,0,9,0,2,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step267453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267454⟩, step267455⟩, True.intro⟩, step267456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267458 : Forces 13 101 13 [1,5,0,0,9,0,2,8,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267459 : Forces 13 101 13 [1,5,12,0,9,0,2,8,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357113 : Forces 13 101 14 [1,5,0,12,9,0,2,8,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357114 : Forces 13 101 14 [1,5,13,12,9,0,2,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357115 : Forces 13 101 14 [1,5,0,12,9,13,2,8,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step357116 : Forces 13 101 14 [1,5,0,12,9,0,2,8,13,11,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step267460 : Forces 13 101 13 [1,5,0,12,9,0,2,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step357113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357114⟩, True.intro⟩, True.intro⟩, step357115⟩, True.intro⟩, True.intro⟩, step357116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267461 : Forces 13 101 13 [1,5,0,0,9,12,2,8,0,11,4,3] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step267462 : Forces 13 101 13 [1,5,0,0,9,0,2,8,12,11,4,3] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step179508 : Forces 13 101 12 [1,5,0,0,9,0,2,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step267458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267459⟩, step267460⟩, True.intro⟩, step267461⟩, True.intro⟩, True.intro⟩, step267462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111852 : Forces 13 101 11 [1,5,0,0,9,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step179503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179504⟩, step179505⟩, True.intro⟩, step179506⟩, True.intro⟩, True.intro⟩, step179507⟩, step179508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59432 : Forces 13 101 10 [1,5,0,0,9,0,2,8,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step111852
  decide +kernel

theorem step59433 : Forces 13 101 10 [1,5,0,0,0,9,2,8,0,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x5494a459218c6)] ?_
  decide +kernel

theorem step179509 : Forces 13 101 12 [1,5,0,0,0,0,2,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step179510 : Forces 13 101 12 [1,5,11,0,0,0,2,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step267463 : Forces 13 101 13 [1,5,0,11,0,0,2,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step267464 : Forces 13 101 13 [1,5,12,11,0,0,2,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step357117 : Forces 13 101 14 [1,5,0,11,12,0,2,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step357118 : Forces 13 101 14 [1,5,13,11,12,0,2,8,9,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step357119 : Forces 13 101 14 [1,5,0,11,12,13,2,8,9,0,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step357120 : Forces 13 101 14 [1,5,0,11,12,0,2,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step267465 : Forces 13 101 13 [1,5,0,11,12,0,2,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step357117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357118⟩, True.intro⟩, True.intro⟩, step357119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357121 : Forces 13 101 14 [1,5,0,11,0,12,2,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357122 : Forces 13 101 14 [1,5,13,11,0,12,2,8,9,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step357123 : Forces 13 101 14 [1,5,0,11,13,12,2,8,9,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e2c518828c2),(2500,p 0x18c6)] ?_
  decide +kernel

theorem step357124 : Forces 13 101 14 [1,5,0,11,0,12,2,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step267466 : Forces 13 101 13 [1,5,0,11,0,12,2,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step357121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357122⟩, True.intro⟩, step357123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267467 : Forces 13 101 13 [1,5,0,11,0,0,2,8,9,12,4,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step179511 : Forces 13 101 12 [1,5,0,11,0,0,2,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step267463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267464⟩, True.intro⟩, step267465⟩, step267466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267468 : Forces 13 101 13 [1,5,0,0,11,0,2,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step267469 : Forces 13 101 13 [1,5,12,0,11,0,2,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step357125 : Forces 13 101 14 [1,5,0,12,11,0,2,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step357126 : Forces 13 101 14 [1,5,13,12,11,0,2,8,9,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step357127 : Forces 13 101 14 [1,5,0,12,11,13,2,8,9,0,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step357128 : Forces 13 101 14 [1,5,0,12,11,0,2,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step267470 : Forces 13 101 13 [1,5,0,12,11,0,2,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step357125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357126⟩, True.intro⟩, True.intro⟩, step357127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267471 : Forces 13 101 13 [1,5,0,0,11,12,2,8,9,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x326292314818a3912c518828c2),(2,p 0xc94a48b24318818c2),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step267472 : Forces 13 101 13 [1,5,0,0,11,0,2,8,9,12,4,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step179512 : Forces 13 101 12 [1,5,0,0,11,0,2,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step267468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267469⟩, step267470⟩, True.intro⟩, step267471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179513 : Forces 13 101 12 [1,5,0,0,0,11,2,8,9,0,4,3] [] Required := by
  refine priced 10002 [(741,p 0xc98a48c520628e44f2c418820c2),(370,p 0x62942c91c318818c2),(3704,p 0x59218c6)] ?_
  decide +kernel

theorem step179514 : Forces 13 101 12 [1,5,0,0,0,0,2,8,9,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step111853 : Forces 13 101 11 [1,5,0,0,0,0,2,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step179509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179510⟩, step179511⟩, step179512⟩, step179513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59434 : Forces 13 101 10 [1,5,0,0,0,0,2,8,9,0,4,3] [] Required := by
  refine advance 6 8 ?_ step111853
  decide +kernel

theorem step59435 : Forces 13 101 10 [1,5,0,0,0,0,2,8,0,9,4,3] [] Required := by
  refine priced 9999 [(588,p 0x19312818939344f2c518828c2),(1177,p 0x12948f2c91c318818c2),(1176,p 0x25291e59218c6),(1765,p 0x162108)] ?_
  decide +kernel

theorem step27570 : Forces 13 101 9 [1,5,0,0,0,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step59429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59430⟩, step59431⟩, step59432⟩, step59433⟩, True.intro⟩, True.intro⟩, step59434⟩, step59435⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
