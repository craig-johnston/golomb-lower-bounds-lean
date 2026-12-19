import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8064 : Forces 13 101 7 [1,0,0,0,0,0,3,5,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32625025272689e5962882),(1,p 0x19316a324a5025272279a4922082),(1,p 0xc98b51325281e69638e1882)] ?_
  decide +kernel

theorem step80733 : Forces 13 101 10 [1,6,0,0,0,0,3,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step141337 : Forces 13 101 11 [1,6,9,0,0,0,3,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step141338 : Forces 13 101 11 [1,6,9,10,0,0,3,5,0,4,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51529281293913c52902946)] ?_
  decide +kernel

theorem step218968 : Forces 13 101 12 [1,6,9,0,10,0,3,5,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218969 : Forces 13 101 12 [1,6,9,11,10,0,3,5,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218970 : Forces 13 101 12 [1,6,9,0,10,11,3,5,0,4,0,2] [] Required := by
  refine priced 10000 [(694,p 0x64c5a8a94940a49c68a41842082102),(139,p 0x19316a2a52502927162106),(1528,p 0xc98b5152528162106),(139,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step218971 : Forces 13 101 12 [1,6,9,0,10,0,3,5,11,4,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step218972 : Forces 13 101 12 [1,6,9,0,10,0,3,5,0,4,11,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step141339 : Forces 13 101 11 [1,6,9,0,10,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step218968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218969⟩, True.intro⟩, step218970⟩, True.intro⟩, True.intro⟩, step218971⟩, True.intro⟩, step218972⟩, True.intro⟩
  decide +kernel

theorem step141340 : Forces 13 101 11 [1,6,9,0,0,10,3,5,0,4,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x19316a2a525029271e58841842082102),(833,p 0x64c5a85922106)] ?_
  decide +kernel

theorem step141341 : Forces 13 101 11 [1,6,9,0,0,0,3,5,10,4,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step141342 : Forces 13 101 11 [1,6,9,0,0,0,3,5,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step80734 : Forces 13 101 10 [1,6,9,0,0,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step141337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141338⟩, step141339⟩, step141340⟩, True.intro⟩, True.intro⟩, step141341⟩, True.intro⟩, step141342⟩, True.intro⟩
  decide +kernel

theorem step141343 : Forces 13 101 11 [1,6,0,9,0,0,3,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step141344 : Forces 13 101 11 [1,6,10,9,0,0,3,5,0,4,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51529281293913c52902946)] ?_
  decide +kernel

theorem step218973 : Forces 13 101 12 [1,6,0,9,10,0,3,5,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step218974 : Forces 13 101 12 [1,6,11,9,10,0,3,5,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218975 : Forces 13 101 12 [1,6,0,9,10,11,3,5,0,4,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step218976 : Forces 13 101 12 [1,6,0,9,10,0,3,5,11,4,0,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step312039 : Forces 13 101 13 [1,6,0,9,10,0,3,5,0,4,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step312040 : Forces 13 101 13 [1,6,12,9,10,0,3,5,0,4,11,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step312041 : Forces 13 101 13 [1,6,0,9,10,12,3,5,0,4,11,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step312042 : Forces 13 101 13 [1,6,0,9,10,0,3,5,12,4,11,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step218977 : Forces 13 101 12 [1,6,0,9,10,0,3,5,0,4,11,2] [] Required := by
  refine splitGap ?_ step312039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312040⟩, True.intro⟩, True.intro⟩, step312041⟩, True.intro⟩, True.intro⟩, step312042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141345 : Forces 13 101 11 [1,6,0,9,10,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step218973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218974⟩, True.intro⟩, True.intro⟩, step218975⟩, True.intro⟩, True.intro⟩, step218976⟩, True.intro⟩, step218977⟩, True.intro⟩
  decide +kernel

theorem step141346 : Forces 13 101 11 [1,6,0,9,0,10,3,5,0,4,0,2] [] Required := by
  refine priced 10002 [(495,p 0x3262d464c4a0624e29262241483c518828c2),(70,p 0x19316a2a525029272239482c418820c2),(530,p 0x19316a2a525025271e294824418820c2),(884,p 0xc96b50529418c6)] ?_
  decide +kernel

theorem step141347 : Forces 13 101 11 [1,6,0,9,0,0,3,5,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step218978 : Forces 13 101 12 [1,6,0,9,0,0,3,5,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step383080 : Forces 13 101 14 [1,6,11,9,0,0,3,5,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step439952 : Forces 13 101 16 [1,6,11,9,13,0,3,5,0,4,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step439953 : Forces 13 101 16 [1,6,11,9,13,15,3,5,0,4,10,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step439954 : Forces 13 101 16 [1,6,11,9,13,0,3,5,15,4,10,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step421583 : Forces 13 101 15 [1,6,11,9,13,0,3,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step439952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439953⟩, True.intro⟩, True.intro⟩, step439954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383081 : Forces 13 101 14 [1,6,11,9,13,0,3,5,0,4,10,2] [] Required := by
  refine advance 9 11 ?_ step421583
  decide +kernel

theorem step383082 : Forces 13 101 14 [1,6,11,9,0,13,3,5,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step383083 : Forces 13 101 14 [1,6,11,9,0,0,3,5,13,4,10,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step312043 : Forces 13 101 13 [1,6,11,9,0,0,3,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step383080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383081⟩, step383082⟩, True.intro⟩, True.intro⟩, step383083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218979 : Forces 13 101 12 [1,6,11,9,0,0,3,5,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step312043
  decide +kernel

theorem step383084 : Forces 13 101 14 [1,6,0,9,11,0,3,5,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383085 : Forces 13 101 14 [1,6,13,9,11,0,3,5,0,4,10,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step383086 : Forces 13 101 14 [1,6,0,9,11,13,3,5,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step383087 : Forces 13 101 14 [1,6,0,9,11,0,3,5,13,4,10,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step312044 : Forces 13 101 13 [1,6,0,9,11,0,3,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step383084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383085⟩, True.intro⟩, True.intro⟩, step383086⟩, True.intro⟩, True.intro⟩, step383087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218980 : Forces 13 101 12 [1,6,0,9,11,0,3,5,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step312044
  decide +kernel

theorem step218981 : Forces 13 101 12 [1,6,0,9,0,11,3,5,0,4,10,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step218982 : Forces 13 101 12 [1,6,0,9,0,0,3,5,11,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step141348 : Forces 13 101 11 [1,6,0,9,0,0,3,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step218978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218979⟩, True.intro⟩, step218980⟩, step218981⟩, True.intro⟩, True.intro⟩, step218982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80735 : Forces 13 101 10 [1,6,0,9,0,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step141343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141344⟩, True.intro⟩, step141345⟩, step141346⟩, True.intro⟩, True.intro⟩, step141347⟩, True.intro⟩, step141348⟩, True.intro⟩
  decide +kernel

theorem step141349 : Forces 13 101 11 [1,6,0,0,9,0,3,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step218983 : Forces 13 101 12 [1,6,10,0,9,0,3,5,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218984 : Forces 13 101 12 [1,6,10,11,9,0,3,5,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218985 : Forces 13 101 12 [1,6,10,0,9,11,3,5,0,4,0,2] [] Required := by
  refine priced 10000 [(694,p 0x64c5a8a94940a49c68a41842082102),(139,p 0x19316a2a52502927162106),(1528,p 0xc98b5152528162106),(139,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step218986 : Forces 13 101 12 [1,6,10,0,9,0,3,5,11,4,0,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step218987 : Forces 13 101 12 [1,6,10,0,9,0,3,5,0,4,11,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141350 : Forces 13 101 11 [1,6,10,0,9,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step218983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218984⟩, True.intro⟩, step218985⟩, True.intro⟩, True.intro⟩, step218986⟩, True.intro⟩, step218987⟩, True.intro⟩
  decide +kernel

theorem step218988 : Forces 13 101 12 [1,6,0,10,9,0,3,5,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step218989 : Forces 13 101 12 [1,6,11,10,9,0,3,5,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218990 : Forces 13 101 12 [1,6,0,10,9,11,3,5,0,4,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step218991 : Forces 13 101 12 [1,6,0,10,9,0,3,5,11,4,0,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step312045 : Forces 13 101 13 [1,6,0,10,9,0,3,5,0,4,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step312046 : Forces 13 101 13 [1,6,12,10,9,0,3,5,0,4,11,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step312047 : Forces 13 101 13 [1,6,0,10,9,12,3,5,0,4,11,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step312048 : Forces 13 101 13 [1,6,0,10,9,0,3,5,12,4,11,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step218992 : Forces 13 101 12 [1,6,0,10,9,0,3,5,0,4,11,2] [] Required := by
  refine splitGap ?_ step312045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312046⟩, True.intro⟩, True.intro⟩, step312047⟩, True.intro⟩, True.intro⟩, step312048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141351 : Forces 13 101 11 [1,6,0,10,9,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step218988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218989⟩, True.intro⟩, True.intro⟩, step218990⟩, True.intro⟩, True.intro⟩, step218991⟩, True.intro⟩, step218992⟩, True.intro⟩
  decide +kernel

theorem step141352 : Forces 13 101 11 [1,6,0,0,9,10,3,5,0,4,0,2] [] Required := by
  refine priced 9994 [(120,p 0x3262d464c4a0624e312618929544818840c2),(121,p 0x3262d464c4a0624e312618929544718838c2),(120,p 0x3262d464c4a0624e292614929344718838c2),(1326,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step141353 : Forces 13 101 11 [1,6,0,0,9,0,3,5,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step218993 : Forces 13 101 12 [1,6,0,0,9,0,3,5,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step383088 : Forces 13 101 14 [1,6,11,0,9,0,3,5,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step439955 : Forces 13 101 16 [1,6,11,13,9,0,3,5,0,4,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step439956 : Forces 13 101 16 [1,6,11,13,9,15,3,5,0,4,10,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step439957 : Forces 13 101 16 [1,6,11,13,9,0,3,5,15,4,10,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step421584 : Forces 13 101 15 [1,6,11,13,9,0,3,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step439955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439956⟩, True.intro⟩, True.intro⟩, step439957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383089 : Forces 13 101 14 [1,6,11,13,9,0,3,5,0,4,10,2] [] Required := by
  refine advance 9 11 ?_ step421584
  decide +kernel

theorem step383090 : Forces 13 101 14 [1,6,11,0,9,13,3,5,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step383091 : Forces 13 101 14 [1,6,11,0,9,0,3,5,13,4,10,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step312049 : Forces 13 101 13 [1,6,11,0,9,0,3,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step383088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383089⟩, True.intro⟩, step383090⟩, True.intro⟩, True.intro⟩, step383091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218994 : Forces 13 101 12 [1,6,11,0,9,0,3,5,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step312049
  decide +kernel

theorem step383092 : Forces 13 101 14 [1,6,0,11,9,0,3,5,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383093 : Forces 13 101 14 [1,6,13,11,9,0,3,5,0,4,10,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step383094 : Forces 13 101 14 [1,6,0,11,9,13,3,5,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step383095 : Forces 13 101 14 [1,6,0,11,9,0,3,5,13,4,10,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step312050 : Forces 13 101 13 [1,6,0,11,9,0,3,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step383092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383093⟩, True.intro⟩, True.intro⟩, step383094⟩, True.intro⟩, True.intro⟩, step383095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218995 : Forces 13 101 12 [1,6,0,11,9,0,3,5,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step312050
  decide +kernel

theorem step218996 : Forces 13 101 12 [1,6,0,0,9,11,3,5,0,4,10,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step218997 : Forces 13 101 12 [1,6,0,0,9,0,3,5,11,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step141354 : Forces 13 101 11 [1,6,0,0,9,0,3,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step218993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218994⟩, step218995⟩, True.intro⟩, step218996⟩, True.intro⟩, True.intro⟩, step218997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80736 : Forces 13 101 10 [1,6,0,0,9,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step141349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141350⟩, step141351⟩, True.intro⟩, step141352⟩, True.intro⟩, True.intro⟩, step141353⟩, True.intro⟩, step141354⟩, True.intro⟩
  decide +kernel

theorem step80737 : Forces 13 101 10 [1,6,0,0,0,9,3,5,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8c98940c49c524c4513c518828c2),(715,p 0x3262d42c91c318818c2)] ?_
  decide +kernel

theorem step80738 : Forces 13 101 10 [1,6,0,0,0,0,3,5,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step80739 : Forces 13 101 10 [1,6,0,0,0,0,3,5,0,4,9,2] [] Required := by
  refine priced 9997 [(357,p 0x19312818939544f2c518828c2),(357,p 0x19312818939344f2c518828c2),(357,p 0x12948f2c91c318818c2),(2500,p 0x1a59218c6)] ?_
  decide +kernel

theorem step38522 : Forces 13 101 9 [1,6,0,0,0,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step80733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80734⟩, step80735⟩, step80736⟩, step80737⟩, True.intro⟩, True.intro⟩, step80738⟩, True.intro⟩, step80739⟩, True.intro⟩
  decide +kernel

theorem step17336 : Forces 13 101 8 [1,6,0,0,0,0,3,5,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step38522
  decide +kernel

theorem step8065 : Forces 13 101 7 [1,6,0,0,0,0,3,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17336
  decide +kernel

theorem step8066 : Forces 13 101 7 [1,0,6,0,0,0,3,5,0,4,0,2] [] Required := by
  refine priced 10003 [(390,p 0xc98b51931281893934511c83162882),(649,p 0xc98b517292814939144b1483122082),(65,p 0xc98b515292814939144b1483122082),(390,p 0x3262d43cb10840e1882),(259,p 0x3262d434b10840e1882)] ?_
  decide +kernel

theorem step8067 : Forces 13 101 7 [1,0,0,6,0,0,3,5,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0xc98b51931281893934482906962882),(715,p 0x19316a1294912c529048e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step17337 : Forces 13 101 8 [1,0,0,0,6,0,3,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step17338 : Forces 13 101 8 [1,7,0,0,6,0,3,5,0,4,0,2] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

theorem step17339 : Forces 13 101 8 [1,0,7,0,6,0,3,5,0,4,0,2] [] Required := by
  refine priced 10002 [(690,p 0x64c5a8c98940c49c99062911c83162882),(344,p 0x3262d45494a088e628b10830e1882),(173,p 0x316b0a1082),(1379,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step17340 : Forces 13 101 8 [1,0,0,7,6,0,3,5,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17341 : Forces 13 101 8 [1,0,0,0,6,7,3,5,0,4,0,2] [] Required := by
  refine priced 9999 [(86,p 0x64c5a8c98940c49c624c3125268a24082),(29,p 0x64c5a8c98940c49c624c2525268a24082),(86,p 0x64c5a8c98940c49c624c25251e79e3882),(891,p 0x19316a324a5025271a4922082),(431,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step17342 : Forces 13 101 8 [1,0,0,0,6,0,3,5,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step17343 : Forces 13 101 8 [1,0,0,0,6,0,3,5,0,4,7,2] [] Required := by
  refine priced 10003 [(702,p 0x19312818939324c5227962882),(87,p 0x12948f1cc51638e1882),(88,p 0x12948f18c51638a1082),(263,p 0x18c61638a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step8068 : Forces 13 101 7 [1,0,0,0,6,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step17337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17338⟩, step17339⟩, step17340⟩, True.intro⟩, step17341⟩, True.intro⟩, True.intro⟩, step17342⟩, True.intro⟩, step17343⟩, True.intro⟩
  decide +kernel

theorem step8069 : Forces 13 101 7 [1,0,0,0,0,6,3,5,0,4,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step8070 : Forces 13 101 7 [1,0,0,0,0,0,3,5,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682689e5962882),(1,p 0x3262d431692279a4922082),(1,p 0x19316a1e69638e1882)] ?_
  decide +kernel

theorem step8071 : Forces 13 101 7 [1,0,0,0,0,0,3,5,0,4,6,2] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step3113 : Forces 13 101 6 [1,0,0,0,0,0,3,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step8064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8065⟩, step8066⟩, step8067⟩, step8068⟩, step8069⟩, True.intro⟩, True.intro⟩, step8070⟩, True.intro⟩, step8071⟩, True.intro⟩
  decide +kernel

theorem step3114 : Forces 13 101 6 [1,0,0,0,0,0,3,0,5,4,0,2] [] Required := by
  refine priced 10002 [(254,p 0x19316a18b49931072a99e7962882),(355,p 0x19316a18b49529072279e5922082),(76,p 0x19316a18b49529071e79e5922082),(356,p 0x19316a18b49325071e79a4922082),(456,p 0x19316a18b49325071e79648e1882),(77,p 0x3c529438e1882)] ?_
  decide +kernel

theorem step8072 : Forces 13 101 7 [1,0,0,0,0,0,3,0,0,4,5,2] [6] Required := by
  refine priced 18 [(1,p 0x65925072689e5962882),(1,p 0x65325072279a4922082),(1,p 0x4d321071e69638e1882)] ?_
  decide +kernel

theorem step8073 : Forces 13 101 7 [1,6,0,0,0,0,3,0,0,4,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step38523 : Forces 13 101 9 [1,0,6,0,0,0,3,0,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step38524 : Forces 13 101 9 [1,8,6,0,0,0,3,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step38525 : Forces 13 101 9 [1,0,6,8,0,0,3,0,0,4,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1964c41c9a239481ca3162882),(741,p 0x194c941c89e314814a3122082),(185,p 0xaa2420e3cb14a40e1882),(185,p 0x9a2420e3cb14a40e1882),(186,p 0x26890838f14a50e1882),(185,p 0x890838f14a50a1082)] ?_
  decide +kernel

theorem step141355 : Forces 13 101 11 [1,0,6,0,8,0,3,0,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step141356 : Forces 13 101 11 [1,10,6,0,8,0,3,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step141357 : Forces 13 101 11 [1,0,6,10,8,0,3,0,0,4,5,2] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831439881cc3162882),(2,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step141358 : Forces 13 101 11 [1,0,6,0,8,10,3,0,0,4,5,2] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e29061082911c83162882),(714,p 0x651210710830b10830e1882),(358,p 0x551210710830b10830e1882),(714,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step312051 : Forces 13 101 13 [1,0,6,0,8,0,3,10,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step312052 : Forces 13 101 13 [1,12,6,0,8,0,3,10,0,4,5,2] [] Required := by
  refine collision 0 2 6 8 13 ?_
  decide +kernel

theorem step312053 : Forces 13 101 13 [1,0,6,12,8,0,3,10,0,4,5,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831439881cc3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step312054 : Forces 13 101 13 [1,0,6,0,8,12,3,10,0,4,5,2] [] Required := by
  refine priced 10006 [(220,p 0x32625031271493111c83162882),(55,p 0x326250312714930f1483122082),(220,p 0x326250312712930f1483122082),(1648,p 0x14948b10830e1882)] ?_
  decide +kernel

theorem step312055 : Forces 13 101 13 [1,0,6,0,8,0,3,10,12,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step218998 : Forces 13 101 12 [1,0,6,0,8,0,3,10,0,4,5,2] [] Required := by
  refine splitGap ?_ step312051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step312052⟩, True.intro⟩, step312053⟩, True.intro⟩, step312054⟩, True.intro⟩, True.intro⟩, step312055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141359 : Forces 13 101 11 [1,0,6,0,8,0,3,10,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step218998
  decide +kernel

theorem step141360 : Forces 13 101 11 [1,0,6,0,8,0,3,0,10,4,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step80740 : Forces 13 101 10 [1,0,6,0,8,0,3,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step141355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141356⟩, True.intro⟩, step141357⟩, True.intro⟩, step141358⟩, True.intro⟩, step141359⟩, step141360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38526 : Forces 13 101 9 [1,0,6,0,8,0,3,0,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step80740
  decide +kernel

theorem step38527 : Forces 13 101 9 [1,0,6,0,0,8,3,0,0,4,5,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step38528 : Forces 13 101 9 [1,0,6,0,0,0,3,8,0,4,5,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step38529 : Forces 13 101 9 [1,0,6,0,0,0,3,0,8,4,5,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step17344 : Forces 13 101 8 [1,0,6,0,0,0,3,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step38523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38524⟩, True.intro⟩, step38525⟩, step38526⟩, step38527⟩, True.intro⟩, step38528⟩, step38529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8074 : Forces 13 101 7 [1,0,6,0,0,0,3,0,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step17344
  decide +kernel

theorem step8075 : Forces 13 101 7 [1,0,0,6,0,0,3,0,0,4,5,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step38530 : Forces 13 101 9 [1,0,0,0,6,0,3,0,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step38531 : Forces 13 101 9 [1,8,0,0,6,0,3,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step141361 : Forces 13 101 11 [1,0,8,0,6,0,3,0,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step141362 : Forces 13 101 11 [1,10,8,0,6,0,3,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step141363 : Forces 13 101 11 [1,0,8,10,6,0,3,0,0,4,5,2] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831439881cc3162882),(2,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step141364 : Forces 13 101 11 [1,0,8,0,6,10,3,0,0,4,5,2] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e29061082911c83162882),(714,p 0x651210710830b10830e1882),(358,p 0x551210710830b10830e1882),(714,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step312056 : Forces 13 101 13 [1,0,8,0,6,0,3,10,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step312057 : Forces 13 101 13 [1,12,8,0,6,0,3,10,0,4,5,2] [] Required := by
  refine collision 0 2 6 8 13 ?_
  decide +kernel

theorem step312058 : Forces 13 101 13 [1,0,8,12,6,0,3,10,0,4,5,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831439881cc3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step312059 : Forces 13 101 13 [1,0,8,0,6,12,3,10,0,4,5,2] [] Required := by
  refine priced 10006 [(220,p 0x32625031271493111c83162882),(55,p 0x326250312714930f1483122082),(220,p 0x326250312712930f1483122082),(1648,p 0x14948b10830e1882)] ?_
  decide +kernel

theorem step312060 : Forces 13 101 13 [1,0,8,0,6,0,3,10,12,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step218999 : Forces 13 101 12 [1,0,8,0,6,0,3,10,0,4,5,2] [] Required := by
  refine splitGap ?_ step312056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step312057⟩, True.intro⟩, step312058⟩, True.intro⟩, step312059⟩, True.intro⟩, True.intro⟩, step312060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141365 : Forces 13 101 11 [1,0,8,0,6,0,3,10,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step218999
  decide +kernel

theorem step141366 : Forces 13 101 11 [1,0,8,0,6,0,3,0,10,4,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step80741 : Forces 13 101 10 [1,0,8,0,6,0,3,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step141361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141362⟩, True.intro⟩, step141363⟩, True.intro⟩, step141364⟩, True.intro⟩, step141365⟩, step141366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38532 : Forces 13 101 9 [1,0,8,0,6,0,3,0,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step80741
  decide +kernel

theorem step141367 : Forces 13 101 11 [1,0,0,8,6,0,3,0,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step141368 : Forces 13 101 11 [1,10,0,8,6,0,3,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step141369 : Forces 13 101 11 [1,0,10,8,6,0,3,0,0,4,5,2] [] Required := by
  refine priced 10004 [(556,p 0xcb2620e44831441881cc3162882),(277,p 0x32890838f18c50e1882),(834,p 0x2a890838f18c50e1882),(277,p 0xaa2420e1cc60e1882)] ?_
  decide +kernel

theorem step141370 : Forces 13 101 11 [1,0,0,8,6,10,3,0,0,4,5,2] [] Required := by
  refine priced 10000 [(303,p 0xcae520e21061082884107962882),(606,p 0x32890838841858e1882),(909,p 0x1944841c48a1082),(152,p 0x1544841c48a1082),(454,p 0x1544841c38a1082),(1061,p 0x44841c38a1082)] ?_
  decide +kernel

theorem step141371 : Forces 13 101 11 [1,0,0,8,6,0,3,10,0,4,5,2] [] Required := by
  refine priced 9998 [(769,p 0xc98940c49c99062883107962882),(385,p 0x731838a1082)] ?_
  decide +kernel

theorem step141372 : Forces 13 101 11 [1,0,0,8,6,0,3,0,10,4,5,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step80742 : Forces 13 101 10 [1,0,0,8,6,0,3,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step141367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141368⟩, step141369⟩, True.intro⟩, True.intro⟩, step141370⟩, True.intro⟩, step141371⟩, step141372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38533 : Forces 13 101 9 [1,0,0,8,6,0,3,0,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step80742
  decide +kernel

theorem step38534 : Forces 13 101 9 [1,0,0,0,6,8,3,0,0,4,5,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step38535 : Forces 13 101 9 [1,0,0,0,6,0,3,8,0,4,5,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step38536 : Forces 13 101 9 [1,0,0,0,6,0,3,0,8,4,5,2] [] Required := by
  refine priced 10004 [(313,p 0xc98839120c51e5962882),(625,p 0x992838f1cc51e58e1882),(312,p 0x992838f1cc51658e1882),(625,p 0x992838f1cc51648e1882)] ?_
  decide +kernel

theorem step17345 : Forces 13 101 8 [1,0,0,0,6,0,3,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step38530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38531⟩, step38532⟩, step38533⟩, True.intro⟩, step38534⟩, True.intro⟩, step38535⟩, step38536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8076 : Forces 13 101 7 [1,0,0,0,6,0,3,0,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step17345
  decide +kernel

theorem step8077 : Forces 13 101 7 [1,0,0,0,0,6,3,0,0,4,5,2] [] Required := by
  refine collision 5 7 9 11 9 ?_
  decide +kernel

theorem step8078 : Forces 13 101 7 [1,0,0,0,0,0,3,6,0,4,5,2] [] Required := by
  refine collision 6 8 9 11 9 ?_
  decide +kernel

theorem step8079 : Forces 13 101 7 [1,0,0,0,0,0,3,0,6,4,5,2] [] Required := by
  refine priced 10002 [(455,p 0x192d072279e5922082),(454,p 0x1325071e79658e1882),(909,p 0x1321071e69648e1882),(909,p 0x21081e59638a1082)] ?_
  decide +kernel

theorem step3115 : Forces 13 101 6 [1,0,0,0,0,0,3,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step8072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8073⟩, step8074⟩, step8075⟩, step8076⟩, step8077⟩, True.intro⟩, step8078⟩, step8079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3116 : Forces 13 101 6 [1,0,0,0,0,0,3,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x1965925072689e5962882),(1,p 0x1965325072279a4922082),(1,p 0x194d321071e69638e1882)] ?_
  decide +kernel

theorem step3117 : Forces 13 101 6 [1,5,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step17346 : Forces 13 101 8 [1,0,5,0,0,0,3,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

end Pure13L101
