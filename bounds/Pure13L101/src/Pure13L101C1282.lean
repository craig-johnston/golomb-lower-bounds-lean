import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37866 : Forces 13 101 9 [1,4,7,0,0,0,3,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step37867 : Forces 13 101 9 [1,4,7,8,0,0,3,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step79585 : Forces 13 101 10 [1,4,7,0,8,0,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step79586 : Forces 13 101 10 [1,4,7,9,8,0,3,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step79587 : Forces 13 101 10 [1,4,7,0,8,9,3,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79588 : Forces 13 101 10 [1,4,7,0,8,0,3,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step140073 : Forces 13 101 11 [1,4,7,0,8,0,3,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140074 : Forces 13 101 11 [1,4,7,10,8,0,3,0,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step140075 : Forces 13 101 11 [1,4,7,0,8,10,3,0,9,6,0,2] [] Required := by
  refine priced 9998 [(833,p 0x19316a18b495290712830841478a41852082902),(209,p 0xc98b5112107162106),(1041,p 0x3262d444841c2108)] ?_
  decide +kernel

theorem step140076 : Forces 13 101 11 [1,4,7,0,8,0,3,10,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step140077 : Forces 13 101 11 [1,4,7,0,8,0,3,0,9,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step79589 : Forces 13 101 10 [1,4,7,0,8,0,3,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step140073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140074⟩, True.intro⟩, step140075⟩, True.intro⟩, step140076⟩, True.intro⟩, True.intro⟩, step140077⟩, True.intro⟩
  decide +kernel

theorem step79590 : Forces 13 101 10 [1,4,7,0,8,0,3,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37868 : Forces 13 101 9 [1,4,7,0,8,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79586⟩, True.intro⟩, step79587⟩, True.intro⟩, step79588⟩, step79589⟩, True.intro⟩, step79590⟩, True.intro⟩
  decide +kernel

theorem step37869 : Forces 13 101 9 [1,4,7,0,0,8,3,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step37870 : Forces 13 101 9 [1,4,7,0,0,0,3,8,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step79591 : Forces 13 101 10 [1,4,7,0,0,0,3,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a278a41852082902),(1,p 0x64c5a862d24c941c89e68841842082102),(1,p 0x3262d44c841c79a2908)] ?_
  decide +kernel

theorem step79592 : Forces 13 101 10 [1,4,7,9,0,0,3,0,8,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a499283913c52902946),(1,p 0x64c5a899283913c52902946)] ?_
  decide +kernel

theorem step140078 : Forces 13 101 11 [1,4,7,0,9,0,3,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140079 : Forces 13 101 11 [1,4,7,10,9,0,3,0,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step439650 : Forces 13 101 16 [1,4,7,0,9,10,3,0,8,6,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step439651 : Forces 13 101 16 [1,4,7,15,9,10,3,0,8,6,0,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step439652 : Forces 13 101 16 [1,4,7,0,9,10,3,15,8,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0xc98b50c5a468a41842082102),(834,p 0xc98b50c5a458841842082102)] ?_
  decide +kernel

theorem step447332 : Forces 13 101 17 [1,4,7,0,9,10,3,0,8,6,15,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step447333 : Forces 13 101 17 [1,4,7,16,9,10,3,0,8,6,15,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step447334 : Forces 13 101 17 [1,4,7,0,9,10,3,16,8,6,15,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step439653 : Forces 13 101 16 [1,4,7,0,9,10,3,0,8,6,15,2] [] Required := by
  refine splitGap ?_ step447332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420991 : Forces 13 101 15 [1,4,7,0,9,10,3,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step439650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439652⟩, True.intro⟩, True.intro⟩, step439653⟩, True.intro⟩
  decide +kernel

theorem step382023 : Forces 13 101 14 [1,4,7,0,9,10,3,0,8,6,0,2] [] Required := by
  refine advance 8 10 ?_ step420991
  decide +kernel

theorem step310524 : Forces 13 101 13 [1,4,7,0,9,10,3,0,8,6,0,2] [] Required := by
  refine advance 5 7 ?_ step382023
  decide +kernel

theorem step217530 : Forces 13 101 12 [1,4,7,0,9,10,3,0,8,6,0,2] [] Required := by
  refine advance 0 3 ?_ step310524
  decide +kernel

theorem step140080 : Forces 13 101 11 [1,4,7,0,9,10,3,0,8,6,0,2] [] Required := by
  refine advance 1 3 ?_ step217530
  decide +kernel

theorem step140081 : Forces 13 101 11 [1,4,7,0,9,0,3,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step140082 : Forces 13 101 11 [1,4,7,0,9,0,3,0,8,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step79593 : Forces 13 101 10 [1,4,7,0,9,0,3,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step140078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140079⟩, True.intro⟩, step140080⟩, True.intro⟩, step140081⟩, True.intro⟩, True.intro⟩, step140082⟩, True.intro⟩
  decide +kernel

theorem step79594 : Forces 13 101 10 [1,4,7,0,0,9,3,0,8,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79595 : Forces 13 101 10 [1,4,7,0,0,0,3,9,8,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step79596 : Forces 13 101 10 [1,4,7,0,0,0,3,0,8,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37871 : Forces 13 101 9 [1,4,7,0,0,0,3,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step79591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79592⟩, step79593⟩, step79594⟩, True.intro⟩, step79595⟩, True.intro⟩, True.intro⟩, step79596⟩, True.intro⟩
  decide +kernel

theorem step37872 : Forces 13 101 9 [1,4,7,0,0,0,3,0,0,6,8,2] [] Required := by
  refine priced 9999 [(612,p 0x1954a41c89e58a41852082902),(408,p 0x1544841c79a58841842082102),(613,p 0x55121071e6922106),(816,p 0x1544841c79a2108),(408,p 0x1544841c7962108),(612,p 0x1344841c6962108)] ?_
  decide +kernel

theorem step16955 : Forces 13 101 8 [1,4,7,0,0,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step37866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37867⟩, step37868⟩, step37869⟩, True.intro⟩, step37870⟩, step37871⟩, True.intro⟩, step37872⟩, True.intro⟩
  decide +kernel

theorem step37873 : Forces 13 101 9 [1,4,0,7,0,0,3,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step37874 : Forces 13 101 9 [1,4,8,7,0,0,3,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step79597 : Forces 13 101 10 [1,4,0,7,8,0,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79598 : Forces 13 101 10 [1,4,9,7,8,0,3,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step140083 : Forces 13 101 11 [1,4,0,7,8,9,3,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step140084 : Forces 13 101 11 [1,4,10,7,8,9,3,0,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step140085 : Forces 13 101 11 [1,4,0,7,8,9,3,10,0,6,0,2] [] Required := by
  refine priced 21 [(1,p 0xc98b519312818938a4984a4a3c718838c2),(1,p 0x3262d46494a04a4e24418820c2)] ?_
  decide +kernel

theorem step140086 : Forces 13 101 11 [1,4,0,7,8,9,3,0,10,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step140087 : Forces 13 101 11 [1,4,0,7,8,9,3,0,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79599 : Forces 13 101 10 [1,4,0,7,8,9,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step140083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140085⟩, step140086⟩, True.intro⟩, step140087⟩, True.intro⟩
  decide +kernel

theorem step140088 : Forces 13 101 11 [1,4,0,7,8,0,3,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140089 : Forces 13 101 11 [1,4,10,7,8,0,3,9,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step140090 : Forces 13 101 11 [1,4,0,7,8,10,3,9,0,6,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140091 : Forces 13 101 11 [1,4,0,7,8,0,3,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140092 : Forces 13 101 11 [1,4,0,7,8,0,3,9,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step79600 : Forces 13 101 10 [1,4,0,7,8,0,3,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step140088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140089⟩, True.intro⟩, True.intro⟩, step140090⟩, True.intro⟩, True.intro⟩, step140091⟩, True.intro⟩, step140092⟩, True.intro⟩
  decide +kernel

theorem step79601 : Forces 13 101 10 [1,4,0,7,8,0,3,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step79602 : Forces 13 101 10 [1,4,0,7,8,0,3,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step37875 : Forces 13 101 9 [1,4,0,7,8,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79598⟩, True.intro⟩, True.intro⟩, step79599⟩, True.intro⟩, step79600⟩, step79601⟩, True.intro⟩, step79602⟩, True.intro⟩
  decide +kernel

theorem step79603 : Forces 13 101 10 [1,4,0,7,0,8,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step79604 : Forces 13 101 10 [1,4,9,7,0,8,3,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step140093 : Forces 13 101 11 [1,4,0,7,9,8,3,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step140094 : Forces 13 101 11 [1,4,10,7,9,8,3,0,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step140095 : Forces 13 101 11 [1,4,0,7,9,8,3,10,0,6,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140096 : Forces 13 101 11 [1,4,0,7,9,8,3,0,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step140097 : Forces 13 101 11 [1,4,0,7,9,8,3,0,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step79605 : Forces 13 101 10 [1,4,0,7,9,8,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step140093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140095⟩, step140096⟩, True.intro⟩, step140097⟩, True.intro⟩
  decide +kernel

theorem step140098 : Forces 13 101 11 [1,4,0,7,0,8,3,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step140099 : Forces 13 101 11 [1,4,10,7,0,8,3,9,0,6,0,2] [] Required := by
  refine priced 10002 [(556,p 0x19316a32525029271293111ca40a51852882942),(833,p 0x19316a2a4a5025271a2948),(833,p 0xc98b5132528162948)] ?_
  decide +kernel

theorem step140100 : Forces 13 101 11 [1,4,0,7,10,8,3,9,0,6,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140101 : Forces 13 101 11 [1,4,0,7,0,8,3,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step140102 : Forces 13 101 11 [1,4,0,7,0,8,3,9,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step79606 : Forces 13 101 10 [1,4,0,7,0,8,3,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step140098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140099⟩, True.intro⟩, step140100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140101⟩, True.intro⟩, step140102⟩, True.intro⟩
  decide +kernel

theorem step79607 : Forces 13 101 10 [1,4,0,7,0,8,3,0,9,6,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step79608 : Forces 13 101 10 [1,4,0,7,0,8,3,0,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37876 : Forces 13 101 9 [1,4,0,7,0,8,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79604⟩, True.intro⟩, step79605⟩, True.intro⟩, True.intro⟩, step79606⟩, step79607⟩, True.intro⟩, step79608⟩, True.intro⟩
  decide +kernel

theorem step79609 : Forces 13 101 10 [1,4,0,7,0,0,3,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step79610 : Forces 13 101 10 [1,4,9,7,0,0,3,8,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step140103 : Forces 13 101 11 [1,4,0,7,9,0,3,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140104 : Forces 13 101 11 [1,4,10,7,9,0,3,8,0,6,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4c83143988),(833,p 0x19316a2a4a50252722318a),(833,p 0x3262d44c94a0398c)] ?_
  decide +kernel

theorem step140105 : Forces 13 101 11 [1,4,0,7,9,10,3,8,0,6,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140106 : Forces 13 101 11 [1,4,0,7,9,0,3,8,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step140107 : Forces 13 101 11 [1,4,0,7,9,0,3,8,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step79611 : Forces 13 101 10 [1,4,0,7,9,0,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step140103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140104⟩, True.intro⟩, True.intro⟩, step140105⟩, True.intro⟩, True.intro⟩, step140106⟩, True.intro⟩, step140107⟩, True.intro⟩
  decide +kernel

theorem step140108 : Forces 13 101 11 [1,4,0,7,0,9,3,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step140109 : Forces 13 101 11 [1,4,10,7,0,9,3,8,0,6,0,2] [] Required := by
  refine priced 10002 [(556,p 0x19316a32525029271293111ca40a51852882942),(833,p 0x19316a2a4a5025271a2948),(833,p 0xc98b5132528162948)] ?_
  decide +kernel

theorem step140110 : Forces 13 101 11 [1,4,0,7,10,9,3,8,0,6,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140111 : Forces 13 101 11 [1,4,0,7,0,9,3,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step140112 : Forces 13 101 11 [1,4,0,7,0,9,3,8,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79612 : Forces 13 101 10 [1,4,0,7,0,9,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step140108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140109⟩, True.intro⟩, step140110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140111⟩, True.intro⟩, step140112⟩, True.intro⟩
  decide +kernel

theorem step79613 : Forces 13 101 10 [1,4,0,7,0,0,3,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step79614 : Forces 13 101 10 [1,4,0,7,0,0,3,8,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step37877 : Forces 13 101 9 [1,4,0,7,0,0,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step79609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79610⟩, True.intro⟩, step79611⟩, step79612⟩, True.intro⟩, True.intro⟩, step79613⟩, True.intro⟩, step79614⟩, True.intro⟩
  decide +kernel

theorem step37878 : Forces 13 101 9 [1,4,0,7,0,0,3,0,8,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step79615 : Forces 13 101 10 [1,4,0,7,0,0,3,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step79616 : Forces 13 101 10 [1,4,9,7,0,0,3,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step79617 : Forces 13 101 10 [1,4,0,7,9,0,3,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step217531 : Forces 13 101 12 [1,4,0,7,0,9,3,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step217532 : Forces 13 101 12 [1,4,11,7,0,9,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step382024 : Forces 13 101 14 [1,4,0,7,11,9,3,0,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step382025 : Forces 13 101 14 [1,4,13,7,11,9,3,0,0,6,8,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step382026 : Forces 13 101 14 [1,4,0,7,11,9,3,13,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step382027 : Forces 13 101 14 [1,4,0,7,11,9,3,0,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step310525 : Forces 13 101 13 [1,4,0,7,11,9,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step382024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382026⟩, step382027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217533 : Forces 13 101 12 [1,4,0,7,11,9,3,0,0,6,8,2] [] Required := by
  refine advance 5 7 ?_ step310525
  decide +kernel

theorem step217534 : Forces 13 101 12 [1,4,0,7,0,9,3,11,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step382028 : Forces 13 101 14 [1,4,0,7,0,9,3,0,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382029 : Forces 13 101 14 [1,4,13,7,0,9,3,0,11,6,8,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step382030 : Forces 13 101 14 [1,4,0,7,13,9,3,0,11,6,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step382031 : Forces 13 101 14 [1,4,0,7,0,9,3,13,11,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step310526 : Forces 13 101 13 [1,4,0,7,0,9,3,0,11,6,8,2] [] Required := by
  refine splitGap ?_ step382028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382029⟩, True.intro⟩, step382030⟩, True.intro⟩, True.intro⟩, step382031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217535 : Forces 13 101 12 [1,4,0,7,0,9,3,0,11,6,8,2] [] Required := by
  refine advance 5 7 ?_ step310526
  decide +kernel

theorem step140113 : Forces 13 101 11 [1,4,0,7,0,9,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step217531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217532⟩, True.intro⟩, step217533⟩, True.intro⟩, True.intro⟩, step217534⟩, step217535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79618 : Forces 13 101 10 [1,4,0,7,0,9,3,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step140113
  decide +kernel

theorem step217536 : Forces 13 101 12 [1,4,0,7,0,0,3,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step217537 : Forces 13 101 12 [1,4,11,7,0,0,3,9,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step382032 : Forces 13 101 14 [1,4,0,7,11,0,3,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382033 : Forces 13 101 14 [1,4,13,7,11,0,3,9,0,6,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step382034 : Forces 13 101 14 [1,4,0,7,11,13,3,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step382035 : Forces 13 101 14 [1,4,0,7,11,0,3,9,13,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step310527 : Forces 13 101 13 [1,4,0,7,11,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step382032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382033⟩, True.intro⟩, True.intro⟩, step382034⟩, True.intro⟩, True.intro⟩, step382035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217538 : Forces 13 101 12 [1,4,0,7,11,0,3,9,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step310527
  decide +kernel

theorem step217539 : Forces 13 101 12 [1,4,0,7,0,11,3,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step217540 : Forces 13 101 12 [1,4,0,7,0,0,3,9,11,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140114 : Forces 13 101 11 [1,4,0,7,0,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step217536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217537⟩, True.intro⟩, step217538⟩, step217539⟩, True.intro⟩, True.intro⟩, step217540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79619 : Forces 13 101 10 [1,4,0,7,0,0,3,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step140114
  decide +kernel

theorem step217541 : Forces 13 101 12 [1,4,0,7,0,0,3,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217542 : Forces 13 101 12 [1,4,11,7,0,0,3,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step310528 : Forces 13 101 13 [1,4,0,7,11,0,3,0,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310529 : Forces 13 101 13 [1,4,12,7,11,0,3,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step310530 : Forces 13 101 13 [1,4,0,7,11,12,3,0,9,6,8,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step310531 : Forces 13 101 13 [1,4,0,7,11,0,3,12,9,6,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step217543 : Forces 13 101 12 [1,4,0,7,11,0,3,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step310528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310529⟩, True.intro⟩, True.intro⟩, step310530⟩, True.intro⟩, step310531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217544 : Forces 13 101 12 [1,4,0,7,0,11,3,0,9,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step217545 : Forces 13 101 12 [1,4,0,7,0,0,3,11,9,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step140115 : Forces 13 101 11 [1,4,0,7,0,0,3,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step217541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217542⟩, True.intro⟩, step217543⟩, step217544⟩, True.intro⟩, step217545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79620 : Forces 13 101 10 [1,4,0,7,0,0,3,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step140115
  decide +kernel

theorem step37879 : Forces 13 101 9 [1,4,0,7,0,0,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step79615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79616⟩, True.intro⟩, step79617⟩, step79618⟩, True.intro⟩, step79619⟩, step79620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16956 : Forces 13 101 8 [1,4,0,7,0,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step37873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37874⟩, True.intro⟩, step37875⟩, step37876⟩, True.intro⟩, step37877⟩, step37878⟩, True.intro⟩, step37879⟩, True.intro⟩
  decide +kernel

end Pure13L101
