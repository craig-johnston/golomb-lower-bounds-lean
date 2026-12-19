import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80325 : Forces 13 101 10 [1,5,0,0,0,0,3,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step80326 : Forces 13 101 10 [1,5,9,0,0,0,3,4,0,8,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step141007 : Forces 13 101 11 [1,5,0,9,0,0,3,4,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step141008 : Forces 13 101 11 [1,5,10,9,0,0,3,4,0,8,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948)] ?_
  decide +kernel

theorem step218641 : Forces 13 101 12 [1,5,0,9,10,0,3,4,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step218642 : Forces 13 101 12 [1,5,11,9,10,0,3,4,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218643 : Forces 13 101 12 [1,5,0,9,10,11,3,4,0,8,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step218644 : Forces 13 101 12 [1,5,0,9,10,0,3,4,11,8,0,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step218645 : Forces 13 101 12 [1,5,0,9,10,0,3,4,0,8,11,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step141009 : Forces 13 101 11 [1,5,0,9,10,0,3,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step218641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218642⟩, True.intro⟩, True.intro⟩, step218643⟩, True.intro⟩, True.intro⟩, step218644⟩, True.intro⟩, step218645⟩, True.intro⟩
  decide +kernel

theorem step141010 : Forces 13 101 11 [1,5,0,9,0,10,3,4,0,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d454a4a0524e252622394824418820c2),(417,p 0x19316a2a5250252722314824418820c2),(417,p 0x19316a2a525025271e294824418820c2),(3333,p 0x5ad6)] ?_
  decide +kernel

theorem step141011 : Forces 13 101 11 [1,5,0,9,0,0,3,4,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step218646 : Forces 13 101 12 [1,5,0,9,0,0,3,4,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step218647 : Forces 13 101 12 [1,5,11,9,0,0,3,4,0,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step218648 : Forces 13 101 12 [1,5,0,9,11,0,3,4,0,8,10,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step218649 : Forces 13 101 12 [1,5,0,9,0,11,3,4,0,8,10,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step218650 : Forces 13 101 12 [1,5,0,9,0,0,3,4,11,8,10,2] [] Required := by
  refine collision 6 9 9 11 18 ?_
  decide +kernel

theorem step141012 : Forces 13 101 11 [1,5,0,9,0,0,3,4,0,8,10,2] [] Required := by
  refine splitGap ?_ step218646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218647⟩, True.intro⟩, step218648⟩, step218649⟩, True.intro⟩, True.intro⟩, step218650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80327 : Forces 13 101 10 [1,5,0,9,0,0,3,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step141007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141008⟩, True.intro⟩, step141009⟩, step141010⟩, True.intro⟩, True.intro⟩, step141011⟩, True.intro⟩, step141012⟩, True.intro⟩
  decide +kernel

theorem step141013 : Forces 13 101 11 [1,5,0,0,9,0,3,4,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step141014 : Forces 13 101 11 [1,5,10,0,9,0,3,4,0,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step218651 : Forces 13 101 12 [1,5,0,10,9,0,3,4,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step218652 : Forces 13 101 12 [1,5,11,10,9,0,3,4,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218653 : Forces 13 101 12 [1,5,0,10,9,11,3,4,0,8,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step218654 : Forces 13 101 12 [1,5,0,10,9,0,3,4,11,8,0,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step218655 : Forces 13 101 12 [1,5,0,10,9,0,3,4,0,8,11,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step141015 : Forces 13 101 11 [1,5,0,10,9,0,3,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step218651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218652⟩, True.intro⟩, True.intro⟩, step218653⟩, True.intro⟩, True.intro⟩, step218654⟩, True.intro⟩, step218655⟩, True.intro⟩
  decide +kernel

theorem step141016 : Forces 13 101 11 [1,5,0,0,9,10,3,4,0,8,0,2] [] Required := by
  refine priced 9994 [(120,p 0x3262d464c4a0624e312618929544818840c2),(121,p 0x3262d464c4a0624e312618929544718838c2),(120,p 0x3262d464c4a0624e292614929344718838c2),(1326,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step141017 : Forces 13 101 11 [1,5,0,0,9,0,3,4,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step218656 : Forces 13 101 12 [1,5,0,0,9,0,3,4,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step382946 : Forces 13 101 14 [1,5,11,0,9,0,3,4,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421505 : Forces 13 101 15 [1,5,11,13,9,0,3,4,0,8,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421506 : Forces 13 101 15 [1,5,11,13,9,14,3,4,0,8,10,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step421507 : Forces 13 101 15 [1,5,11,13,9,0,3,4,14,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step382947 : Forces 13 101 14 [1,5,11,13,9,0,3,4,0,8,10,2] [] Required := by
  refine splitGap ?_ step421505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421506⟩, True.intro⟩, True.intro⟩, step421507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382948 : Forces 13 101 14 [1,5,11,0,9,13,3,4,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step382949 : Forces 13 101 14 [1,5,11,0,9,0,3,4,13,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step311775 : Forces 13 101 13 [1,5,11,0,9,0,3,4,0,8,10,2] [] Required := by
  refine splitGap ?_ step382946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382947⟩, True.intro⟩, step382948⟩, True.intro⟩, True.intro⟩, step382949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218657 : Forces 13 101 12 [1,5,11,0,9,0,3,4,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step311775
  decide +kernel

theorem step218658 : Forces 13 101 12 [1,5,0,11,9,0,3,4,0,8,10,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step218659 : Forces 13 101 12 [1,5,0,0,9,11,3,4,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step218660 : Forces 13 101 12 [1,5,0,0,9,0,3,4,11,8,10,2] [] Required := by
  refine collision 6 9 9 11 18 ?_
  decide +kernel

theorem step141018 : Forces 13 101 11 [1,5,0,0,9,0,3,4,0,8,10,2] [] Required := by
  refine splitGap ?_ step218656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218657⟩, step218658⟩, True.intro⟩, step218659⟩, True.intro⟩, True.intro⟩, step218660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80328 : Forces 13 101 10 [1,5,0,0,9,0,3,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step141013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141014⟩, step141015⟩, True.intro⟩, step141016⟩, True.intro⟩, True.intro⟩, step141017⟩, True.intro⟩, step141018⟩, True.intro⟩
  decide +kernel

theorem step80329 : Forces 13 101 10 [1,5,0,0,0,9,3,4,0,8,0,2] [] Required := by
  refine priced 10003 [(385,p 0x64c5a8c98940c49c524c45134518828c2),(384,p 0x64c5a8a94940a49c4a4c44b24418820c2),(385,p 0x3262d454a4a04a4e44b24418820c2),(1538,p 0xc5ac59218c6)] ?_
  decide +kernel

theorem step80330 : Forces 13 101 10 [1,5,0,0,0,0,3,4,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step141019 : Forces 13 101 11 [1,5,0,0,0,0,3,4,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step311776 : Forces 13 101 13 [1,5,10,0,0,0,3,4,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a278a41852082902),(1,p 0xc92940949c89e68841842082102),(1,p 0x4c94a079a2908)] ?_
  decide +kernel

theorem step311777 : Forces 13 101 13 [1,5,10,12,0,0,3,4,0,8,9,2] [] Required := by
  refine priced 4 [(1,p 0xa92940949c89a2948)] ?_
  decide +kernel

theorem step382950 : Forces 13 101 14 [1,5,10,0,12,0,3,4,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421508 : Forces 13 101 15 [1,5,10,13,12,0,3,4,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421509 : Forces 13 101 15 [1,5,10,13,12,14,3,4,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step421510 : Forces 13 101 15 [1,5,10,13,12,0,3,4,14,8,9,2] [] Required := by
  refine collision 2 5 7 11 35 ?_
  decide +kernel

theorem step382951 : Forces 13 101 14 [1,5,10,13,12,0,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step421508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421509⟩, True.intro⟩, True.intro⟩, step421510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382952 : Forces 13 101 14 [1,5,10,0,12,13,3,4,0,8,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step382953 : Forces 13 101 14 [1,5,10,0,12,0,3,4,13,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step311778 : Forces 13 101 13 [1,5,10,0,12,0,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step382950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382951⟩, True.intro⟩, step382952⟩, True.intro⟩, True.intro⟩, step382953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311779 : Forces 13 101 13 [1,5,10,0,0,12,3,4,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step311780 : Forces 13 101 13 [1,5,10,0,0,0,3,4,12,8,9,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step218661 : Forces 13 101 12 [1,5,10,0,0,0,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step311776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311777⟩, step311778⟩, step311779⟩, True.intro⟩, True.intro⟩, step311780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141020 : Forces 13 101 11 [1,5,10,0,0,0,3,4,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218661
  decide +kernel

theorem step311781 : Forces 13 101 13 [1,5,0,10,0,0,3,4,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step311782 : Forces 13 101 13 [1,5,12,10,0,0,3,4,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382954 : Forces 13 101 14 [1,5,0,10,12,0,3,4,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382955 : Forces 13 101 14 [1,5,13,10,12,0,3,4,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421511 : Forces 13 101 15 [1,5,0,10,12,13,3,4,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421512 : Forces 13 101 15 [1,5,14,10,12,13,3,4,0,8,9,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step421513 : Forces 13 101 15 [1,5,0,10,12,13,3,4,14,8,9,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step382956 : Forces 13 101 14 [1,5,0,10,12,13,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step421511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382957 : Forces 13 101 14 [1,5,0,10,12,0,3,4,13,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step311783 : Forces 13 101 13 [1,5,0,10,12,0,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step382954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382955⟩, True.intro⟩, True.intro⟩, step382956⟩, True.intro⟩, True.intro⟩, step382957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311784 : Forces 13 101 13 [1,5,0,10,0,12,3,4,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step311785 : Forces 13 101 13 [1,5,0,10,0,0,3,4,12,8,9,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step218662 : Forces 13 101 12 [1,5,0,10,0,0,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step311781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311782⟩, True.intro⟩, step311783⟩, step311784⟩, True.intro⟩, True.intro⟩, step311785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141021 : Forces 13 101 11 [1,5,0,10,0,0,3,4,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218662
  decide +kernel

theorem step311786 : Forces 13 101 13 [1,5,0,0,10,0,3,4,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311787 : Forces 13 101 13 [1,5,12,0,10,0,3,4,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382958 : Forces 13 101 14 [1,5,0,12,10,0,3,4,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382959 : Forces 13 101 14 [1,5,13,12,10,0,3,4,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421514 : Forces 13 101 15 [1,5,0,12,10,13,3,4,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421515 : Forces 13 101 15 [1,5,14,12,10,13,3,4,0,8,9,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step421516 : Forces 13 101 15 [1,5,0,12,10,13,3,4,14,8,9,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step382960 : Forces 13 101 14 [1,5,0,12,10,13,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step421514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382961 : Forces 13 101 14 [1,5,0,12,10,0,3,4,13,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step311788 : Forces 13 101 13 [1,5,0,12,10,0,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step382958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382959⟩, True.intro⟩, True.intro⟩, step382960⟩, True.intro⟩, True.intro⟩, step382961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311789 : Forces 13 101 13 [1,5,0,0,10,12,3,4,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step311790 : Forces 13 101 13 [1,5,0,0,10,0,3,4,12,8,9,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step218663 : Forces 13 101 12 [1,5,0,0,10,0,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step311786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311787⟩, step311788⟩, True.intro⟩, step311789⟩, True.intro⟩, True.intro⟩, step311790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141022 : Forces 13 101 11 [1,5,0,0,10,0,3,4,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218663
  decide +kernel

theorem step141023 : Forces 13 101 11 [1,5,0,0,0,10,3,4,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step141024 : Forces 13 101 11 [1,5,0,0,0,0,3,4,10,8,9,2] [] Required := by
  refine collision 6 9 9 11 17 ?_
  decide +kernel

theorem step80331 : Forces 13 101 10 [1,5,0,0,0,0,3,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step141019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141020⟩, step141021⟩, step141022⟩, step141023⟩, True.intro⟩, True.intro⟩, step141024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38317 : Forces 13 101 9 [1,5,0,0,0,0,3,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step80325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80326⟩, step80327⟩, step80328⟩, step80329⟩, True.intro⟩, True.intro⟩, step80330⟩, True.intro⟩, step80331⟩, True.intro⟩
  decide +kernel

theorem step80332 : Forces 13 101 10 [1,5,0,0,0,0,3,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step80333 : Forces 13 101 10 [1,5,9,0,0,0,3,4,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step218664 : Forces 13 101 12 [1,5,0,9,0,0,3,4,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step218665 : Forces 13 101 12 [1,5,11,9,0,0,3,4,0,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x32a92940949c89e2948),(1,p 0x32a92940949c8962948),(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step311791 : Forces 13 101 13 [1,5,0,9,11,0,3,4,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382962 : Forces 13 101 14 [1,5,12,9,11,0,3,4,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382963 : Forces 13 101 14 [1,5,12,9,11,13,3,4,0,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step382964 : Forces 13 101 14 [1,5,12,9,11,0,3,4,13,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step382965 : Forces 13 101 14 [1,5,12,9,11,0,3,4,0,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step311792 : Forces 13 101 13 [1,5,12,9,11,0,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step382962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382963⟩, True.intro⟩, True.intro⟩, step382964⟩, step382965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382966 : Forces 13 101 14 [1,5,0,9,11,12,3,4,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382967 : Forces 13 101 14 [1,5,13,9,11,12,3,4,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step382968 : Forces 13 101 14 [1,5,0,9,11,12,3,4,13,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step382969 : Forces 13 101 14 [1,5,0,9,11,12,3,4,0,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step311793 : Forces 13 101 13 [1,5,0,9,11,12,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step382966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382968⟩, step382969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311794 : Forces 13 101 13 [1,5,0,9,11,0,3,4,12,0,8,2] [] Required := by
  refine priced 10003 [(270,p 0xc98a48c520628e54931441883c518828c2),(271,p 0xc98a48c520628e54931441882c518828c2),(270,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step311795 : Forces 13 101 13 [1,5,0,9,11,0,3,4,0,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step218666 : Forces 13 101 12 [1,5,0,9,11,0,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step311791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311792⟩, True.intro⟩, True.intro⟩, step311793⟩, True.intro⟩, True.intro⟩, step311794⟩, step311795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311796 : Forces 13 101 13 [1,5,0,9,0,11,3,4,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step311797 : Forces 13 101 13 [1,5,12,9,0,11,3,4,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step382970 : Forces 13 101 14 [1,5,0,9,12,11,3,4,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382971 : Forces 13 101 14 [1,5,13,9,12,11,3,4,0,0,8,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step382972 : Forces 13 101 14 [1,5,0,9,12,11,3,4,13,0,8,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e2c518828c2),(833,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step382973 : Forces 13 101 14 [1,5,0,9,12,11,3,4,0,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step311798 : Forces 13 101 13 [1,5,0,9,12,11,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step382970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382972⟩, step382973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311799 : Forces 13 101 13 [1,5,0,9,0,11,3,4,12,0,8,2] [] Required := by
  refine priced 5002 [(345,p 0xc98a48c520628e294626414834518828c2),(517,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step382974 : Forces 13 101 14 [1,5,0,9,0,11,3,4,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382975 : Forces 13 101 14 [1,5,13,9,0,11,3,4,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step382976 : Forces 13 101 14 [1,5,0,9,13,11,3,4,0,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step382977 : Forces 13 101 14 [1,5,0,9,0,11,3,4,13,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step311800 : Forces 13 101 13 [1,5,0,9,0,11,3,4,0,12,8,2] [] Required := by
  refine splitGap ?_ step382974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382975⟩, True.intro⟩, step382976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218667 : Forces 13 101 12 [1,5,0,9,0,11,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step311796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311797⟩, True.intro⟩, step311798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311799⟩, step311800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218668 : Forces 13 101 12 [1,5,0,9,0,0,3,4,11,0,8,2] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40c51c9a641482c518828c2),(179,p 0xc94a48a520896294824418820c2),(536,p 0xa528896294824318818c2)] ?_
  decide +kernel

theorem step311801 : Forces 13 101 13 [1,5,0,9,0,0,3,4,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step311802 : Forces 13 101 13 [1,5,12,9,0,0,3,4,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311803 : Forces 13 101 13 [1,5,0,9,12,0,3,4,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step311804 : Forces 13 101 13 [1,5,0,9,0,12,3,4,0,11,8,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step311805 : Forces 13 101 13 [1,5,0,9,0,0,3,4,12,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step218669 : Forces 13 101 12 [1,5,0,9,0,0,3,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step311801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311802⟩, True.intro⟩, step311803⟩, step311804⟩, True.intro⟩, True.intro⟩, step311805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141025 : Forces 13 101 11 [1,5,0,9,0,0,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step218664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218665⟩, True.intro⟩, step218666⟩, step218667⟩, True.intro⟩, True.intro⟩, step218668⟩, step218669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80334 : Forces 13 101 10 [1,5,0,9,0,0,3,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141025
  decide +kernel

theorem step218670 : Forces 13 101 12 [1,5,0,0,9,0,3,4,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311806 : Forces 13 101 13 [1,5,11,0,9,0,3,4,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step382978 : Forces 13 101 14 [1,5,11,12,9,0,3,4,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382979 : Forces 13 101 14 [1,5,11,12,9,13,3,4,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step382980 : Forces 13 101 14 [1,5,11,12,9,0,3,4,13,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step382981 : Forces 13 101 14 [1,5,11,12,9,0,3,4,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step311807 : Forces 13 101 13 [1,5,11,12,9,0,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step382978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382979⟩, True.intro⟩, True.intro⟩, step382980⟩, step382981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311808 : Forces 13 101 13 [1,5,11,0,9,12,3,4,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step311809 : Forces 13 101 13 [1,5,11,0,9,0,3,4,12,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step382982 : Forces 13 101 14 [1,5,11,0,9,0,3,4,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382983 : Forces 13 101 14 [1,5,11,13,9,0,3,4,0,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step382984 : Forces 13 101 14 [1,5,11,0,9,13,3,4,0,12,8,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step382985 : Forces 13 101 14 [1,5,11,0,9,0,3,4,13,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step311810 : Forces 13 101 13 [1,5,11,0,9,0,3,4,0,12,8,2] [] Required := by
  refine splitGap ?_ step382982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382983⟩, True.intro⟩, step382984⟩, True.intro⟩, True.intro⟩, step382985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218671 : Forces 13 101 12 [1,5,11,0,9,0,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step311806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311807⟩, True.intro⟩, step311808⟩, True.intro⟩, True.intro⟩, step311809⟩, step311810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311811 : Forces 13 101 13 [1,5,0,11,9,0,3,4,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382986 : Forces 13 101 14 [1,5,12,11,9,0,3,4,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step382987 : Forces 13 101 14 [1,5,12,11,9,13,3,4,0,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step382988 : Forces 13 101 14 [1,5,12,11,9,0,3,4,13,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step382989 : Forces 13 101 14 [1,5,12,11,9,0,3,4,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step311812 : Forces 13 101 13 [1,5,12,11,9,0,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step382986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382987⟩, True.intro⟩, True.intro⟩, step382988⟩, step382989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382990 : Forces 13 101 14 [1,5,0,11,9,12,3,4,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382991 : Forces 13 101 14 [1,5,13,11,9,12,3,4,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step382992 : Forces 13 101 14 [1,5,0,11,9,12,3,4,13,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step382993 : Forces 13 101 14 [1,5,0,11,9,12,3,4,0,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step311813 : Forces 13 101 13 [1,5,0,11,9,12,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step382990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382992⟩, step382993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311814 : Forces 13 101 13 [1,5,0,11,9,0,3,4,12,0,8,2] [] Required := by
  refine priced 10003 [(270,p 0xc98a48c520628e54931441883c518828c2),(271,p 0xc98a48c520628e54931441882c518828c2),(270,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step311815 : Forces 13 101 13 [1,5,0,11,9,0,3,4,0,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step218672 : Forces 13 101 12 [1,5,0,11,9,0,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step311811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311812⟩, True.intro⟩, True.intro⟩, step311813⟩, True.intro⟩, True.intro⟩, step311814⟩, step311815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218673 : Forces 13 101 12 [1,5,0,0,9,11,3,4,0,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e29261292912c518828c2),(6,p 0x653252812938b24318818c2)] ?_
  decide +kernel

theorem step218674 : Forces 13 101 12 [1,5,0,0,9,0,3,4,11,0,8,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51ca92629134518828c2),(416,p 0x19314918a40b51c99262912c518828c2)] ?_
  decide +kernel

theorem step311816 : Forces 13 101 13 [1,5,0,0,9,0,3,4,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step382994 : Forces 13 101 14 [1,5,12,0,9,0,3,4,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421517 : Forces 13 101 15 [1,5,12,13,9,0,3,4,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421518 : Forces 13 101 15 [1,5,12,13,9,14,3,4,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step421519 : Forces 13 101 15 [1,5,12,13,9,0,3,4,14,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step382995 : Forces 13 101 14 [1,5,12,13,9,0,3,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step421517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421518⟩, True.intro⟩, True.intro⟩, step421519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382996 : Forces 13 101 14 [1,5,12,0,9,13,3,4,0,11,8,2] [] Required := by
  refine priced 3 [(1,p 0x264a502527162106)] ?_
  decide +kernel

theorem step382997 : Forces 13 101 14 [1,5,12,0,9,0,3,4,13,11,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step311817 : Forces 13 101 13 [1,5,12,0,9,0,3,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step382994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382995⟩, True.intro⟩, step382996⟩, True.intro⟩, True.intro⟩, step382997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311818 : Forces 13 101 13 [1,5,0,12,9,0,3,4,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step311819 : Forces 13 101 13 [1,5,0,0,9,12,3,4,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step311820 : Forces 13 101 13 [1,5,0,0,9,0,3,4,12,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step218675 : Forces 13 101 12 [1,5,0,0,9,0,3,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step311816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311817⟩, step311818⟩, True.intro⟩, step311819⟩, True.intro⟩, True.intro⟩, step311820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141026 : Forces 13 101 11 [1,5,0,0,9,0,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step218670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218671⟩, step218672⟩, True.intro⟩, step218673⟩, True.intro⟩, True.intro⟩, step218674⟩, step218675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80335 : Forces 13 101 10 [1,5,0,0,9,0,3,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141026
  decide +kernel

theorem step80336 : Forces 13 101 10 [1,5,0,0,0,9,3,4,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5494a459218c6)] ?_
  decide +kernel

theorem step80337 : Forces 13 101 10 [1,5,0,0,0,0,3,4,9,0,8,2] [] Required := by
  refine priced 9998 [(469,p 0x326292314818a3934d12c518828c2),(156,p 0x326292314818a3934cf2c518828c2),(156,p 0x326292314818a39344f2c518828c2),(625,p 0x14a5112c924318818c2),(469,p 0x59218c6)] ?_
  decide +kernel

theorem step218676 : Forces 13 101 12 [1,5,0,0,0,0,3,4,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step218677 : Forces 13 101 12 [1,5,11,0,0,0,3,4,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step311821 : Forces 13 101 13 [1,5,0,11,0,0,3,4,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step311822 : Forces 13 101 13 [1,5,12,11,0,0,3,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382998 : Forces 13 101 14 [1,5,0,11,12,0,3,4,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382999 : Forces 13 101 14 [1,5,13,11,12,0,3,4,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421520 : Forces 13 101 15 [1,5,0,11,12,13,3,4,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421521 : Forces 13 101 15 [1,5,14,11,12,13,3,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step421522 : Forces 13 101 15 [1,5,0,11,12,13,3,4,14,9,8,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step383000 : Forces 13 101 14 [1,5,0,11,12,13,3,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step421520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383001 : Forces 13 101 14 [1,5,0,11,12,0,3,4,13,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step311823 : Forces 13 101 13 [1,5,0,11,12,0,3,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step382998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382999⟩, True.intro⟩, True.intro⟩, step383000⟩, True.intro⟩, True.intro⟩, step383001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311824 : Forces 13 101 13 [1,5,0,11,0,12,3,4,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step311825 : Forces 13 101 13 [1,5,0,11,0,0,3,4,12,9,8,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step218678 : Forces 13 101 12 [1,5,0,11,0,0,3,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step311821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311822⟩, True.intro⟩, step311823⟩, step311824⟩, True.intro⟩, True.intro⟩, step311825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311826 : Forces 13 101 13 [1,5,0,0,11,0,3,4,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311827 : Forces 13 101 13 [1,5,12,0,11,0,3,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step383002 : Forces 13 101 14 [1,5,0,12,11,0,3,4,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383003 : Forces 13 101 14 [1,5,13,12,11,0,3,4,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421523 : Forces 13 101 15 [1,5,0,12,11,13,3,4,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421524 : Forces 13 101 15 [1,5,14,12,11,13,3,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step421525 : Forces 13 101 15 [1,5,0,12,11,13,3,4,14,9,8,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step383004 : Forces 13 101 14 [1,5,0,12,11,13,3,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step421523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383005 : Forces 13 101 14 [1,5,0,12,11,0,3,4,13,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step311828 : Forces 13 101 13 [1,5,0,12,11,0,3,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step383002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383003⟩, True.intro⟩, True.intro⟩, step383004⟩, True.intro⟩, True.intro⟩, step383005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311829 : Forces 13 101 13 [1,5,0,0,11,12,3,4,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step311830 : Forces 13 101 13 [1,5,0,0,11,0,3,4,12,9,8,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step218679 : Forces 13 101 12 [1,5,0,0,11,0,3,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step311826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311827⟩, step311828⟩, True.intro⟩, step311829⟩, True.intro⟩, True.intro⟩, step311830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218680 : Forces 13 101 12 [1,5,0,0,0,11,3,4,0,9,8,2] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c524c4512c518828c2),(1,p 0x264a502c91c318818c2),(4,p 0x59218c6)] ?_
  decide +kernel

theorem step218681 : Forces 13 101 12 [1,5,0,0,0,0,3,4,11,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step141027 : Forces 13 101 11 [1,5,0,0,0,0,3,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step218676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218677⟩, step218678⟩, step218679⟩, step218680⟩, True.intro⟩, True.intro⟩, step218681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80338 : Forces 13 101 10 [1,5,0,0,0,0,3,4,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step141027
  decide +kernel

theorem step38318 : Forces 13 101 9 [1,5,0,0,0,0,3,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step80332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80333⟩, step80334⟩, step80335⟩, step80336⟩, True.intro⟩, True.intro⟩, step80337⟩, step80338⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
