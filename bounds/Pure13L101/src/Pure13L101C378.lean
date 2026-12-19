import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27246 : Forces 13 101 9 [1,4,0,0,7,0,2,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58988 : Forces 13 101 10 [1,4,8,0,7,0,2,0,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step58989 : Forces 13 101 10 [1,4,8,9,7,0,2,0,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step58990 : Forces 13 101 10 [1,4,8,0,7,9,2,0,0,6,0,3] [] Required := by
  refine priced 10003 [(667,p 0x3262d4655290712830841478a41852082902),(2000,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step58991 : Forces 13 101 10 [1,4,8,0,7,0,2,9,0,6,0,3] [] Required := by
  refine priced 10002 [(455,p 0x3262d464a4a0524e44831468a41852082902),(454,p 0x3262d464a4a0524e44831458a41852082902),(455,p 0xc98b51525281293911cc5162106),(909,p 0x192d6a1294873182108)] ?_
  decide +kernel

theorem step58992 : Forces 13 101 10 [1,4,8,0,7,0,2,0,9,6,0,3] [] Required := by
  refine priced 10002 [(86,p 0x3262d431692a520e4c831478a41852082902),(431,p 0x3262d431692a520e44731478a41852082902),(690,p 0x3262d431692a520e44731458a41842082102),(690,p 0x19316a22420e3c73142108)] ?_
  decide +kernel

theorem step58993 : Forces 13 101 10 [1,4,8,0,7,0,2,0,0,6,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step27247 : Forces 13 101 9 [1,4,8,0,7,0,2,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step58988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58989⟩, True.intro⟩, step58990⟩, True.intro⟩, step58991⟩, step58992⟩, True.intro⟩, step58993⟩, True.intro⟩
  decide +kernel

theorem step27248 : Forces 13 101 9 [1,4,0,8,7,0,2,0,0,6,0,3] [] Required := by
  refine priced 25 [(1,p 0x64c5a8caa520e4c831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step27249 : Forces 13 101 9 [1,4,0,0,7,8,2,0,0,6,0,3] [] Required := by
  refine priced 9999 [(265,p 0x64c5a8cb2620e31061482913c718838c2),(158,p 0x64c5a8cb2620e29061282913c718838c2),(1217,p 0x19316a2a890838b1c318818c2),(371,p 0xb5ac2108)] ?_
  decide +kernel

theorem step58994 : Forces 13 101 10 [1,4,0,0,7,0,2,8,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178699 : Forces 13 101 12 [1,4,9,0,7,0,2,8,0,6,0,3] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step178700 : Forces 13 101 12 [1,4,9,11,7,0,2,8,0,6,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step178701 : Forces 13 101 12 [1,4,9,0,7,11,2,8,0,6,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178702 : Forces 13 101 12 [1,4,9,0,7,0,2,8,11,6,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step178703 : Forces 13 101 12 [1,4,9,0,7,0,2,8,0,6,11,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step111364 : Forces 13 101 11 [1,4,9,0,7,0,2,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step178699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178700⟩, True.intro⟩, step178701⟩, True.intro⟩, True.intro⟩, step178702⟩, True.intro⟩, step178703⟩, True.intro⟩
  decide +kernel

theorem step58995 : Forces 13 101 10 [1,4,9,0,7,0,2,8,0,6,0,3] [] Required := by
  refine advance 6 8 ?_ step111364
  decide +kernel

theorem step58996 : Forces 13 101 10 [1,4,0,9,7,0,2,8,0,6,0,3] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0624e54931441882c518828c2),(833,p 0x3262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step58997 : Forces 13 101 10 [1,4,0,0,7,9,2,8,0,6,0,3] [] Required := by
  refine priced 9999 [(1176,p 0x19316a2e5250292712930f2c418820c2),(589,p 0x192d6a1294891c318818c2)] ?_
  decide +kernel

theorem step58998 : Forces 13 101 10 [1,4,0,0,7,0,2,8,9,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step178704 : Forces 13 101 12 [1,4,0,0,7,0,2,8,0,6,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178705 : Forces 13 101 12 [1,4,11,0,7,0,2,8,0,6,9,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step178706 : Forces 13 101 12 [1,4,0,11,7,0,2,8,0,6,9,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step178707 : Forces 13 101 12 [1,4,0,0,7,11,2,8,0,6,9,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step178708 : Forces 13 101 12 [1,4,0,0,7,0,2,8,11,6,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111365 : Forces 13 101 11 [1,4,0,0,7,0,2,8,0,6,9,3] [] Required := by
  refine splitGap ?_ step178704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178705⟩, step178706⟩, True.intro⟩, step178707⟩, True.intro⟩, True.intro⟩, step178708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58999 : Forces 13 101 10 [1,4,0,0,7,0,2,8,0,6,9,3] [] Required := by
  refine advance 6 8 ?_ step111365
  decide +kernel

theorem step27250 : Forces 13 101 9 [1,4,0,0,7,0,2,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step58994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58995⟩, step58996⟩, True.intro⟩, step58997⟩, True.intro⟩, True.intro⟩, step58998⟩, True.intro⟩, step58999⟩, True.intro⟩
  decide +kernel

theorem step59000 : Forces 13 101 10 [1,4,0,0,7,0,2,0,8,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59001 : Forces 13 101 10 [1,4,9,0,7,0,2,0,8,6,0,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step59002 : Forces 13 101 10 [1,4,0,9,7,0,2,0,8,6,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e4c831439882c518828c2),(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step59003 : Forces 13 101 10 [1,4,0,0,7,9,2,0,8,6,0,3] [] Required := by
  refine priced 10000 [(455,p 0x3262d431692a520e250610828f2c518828c2),(454,p 0x3262d431692a520e250610828f2c418820c2),(909,p 0xc98b50b5a4890838b1c318818c2)] ?_
  decide +kernel

theorem step59004 : Forces 13 101 10 [1,4,0,0,7,0,2,9,8,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step111366 : Forces 13 101 11 [1,4,0,0,7,0,2,0,8,6,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111367 : Forces 13 101 11 [1,4,10,0,7,0,2,0,8,6,9,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111368 : Forces 13 101 11 [1,4,0,10,7,0,2,0,8,6,9,3] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step111369 : Forces 13 101 11 [1,4,0,0,7,10,2,0,8,6,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111370 : Forces 13 101 11 [1,4,0,0,7,0,2,10,8,6,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step59005 : Forces 13 101 10 [1,4,0,0,7,0,2,0,8,6,9,3] [] Required := by
  refine splitGap ?_ step111366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111367⟩, step111368⟩, True.intro⟩, step111369⟩, True.intro⟩, step111370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27251 : Forces 13 101 9 [1,4,0,0,7,0,2,0,8,6,0,3] [] Required := by
  refine splitGap ?_ step59000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59001⟩, step59002⟩, True.intro⟩, step59003⟩, True.intro⟩, step59004⟩, True.intro⟩, True.intro⟩, step59005⟩, True.intro⟩
  decide +kernel

theorem step59006 : Forces 13 101 10 [1,4,0,0,7,0,2,0,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59007 : Forces 13 101 10 [1,4,9,0,7,0,2,0,0,6,8,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step111371 : Forces 13 101 11 [1,4,0,9,7,0,2,0,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111372 : Forces 13 101 11 [1,4,10,9,7,0,2,0,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111373 : Forces 13 101 11 [1,4,0,9,7,10,2,0,0,6,8,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step356390 : Forces 13 101 14 [1,4,0,9,7,0,2,10,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356391 : Forces 13 101 14 [1,4,13,9,7,0,2,10,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450522 : Forces 13 101 19 [1,4,0,9,7,13,2,10,0,6,8,3] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450523 : Forces 13 101 19 [1,4,18,9,7,13,2,10,0,6,8,3] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step450524 : Forces 13 101 19 [1,4,0,9,7,13,2,10,18,6,8,3] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step449370 : Forces 13 101 18 [1,4,0,9,7,13,2,10,0,6,8,3] [] Required := by
  refine splitGap ?_ step450522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445004 : Forces 13 101 17 [1,4,0,9,7,13,2,10,0,6,8,3] [] Required := by
  refine advance 9 12 ?_ step449370
  decide +kernel

theorem step433648 : Forces 13 101 16 [1,4,0,9,7,13,2,10,0,6,8,3] [] Required := by
  refine advance 3 5 ?_ step445004
  decide +kernel

theorem step407569 : Forces 13 101 15 [1,4,0,9,7,13,2,10,0,6,8,3] [] Required := by
  refine advance 5 7 ?_ step433648
  decide +kernel

theorem step356392 : Forces 13 101 14 [1,4,0,9,7,13,2,10,0,6,8,3] [] Required := by
  refine advance 9 11 ?_ step407569
  decide +kernel

theorem step356393 : Forces 13 101 14 [1,4,0,9,7,0,2,10,13,6,8,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step266655 : Forces 13 101 13 [1,4,0,9,7,0,2,10,0,6,8,3] [] Required := by
  refine splitGap ?_ step356390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356391⟩, True.intro⟩, True.intro⟩, step356392⟩, True.intro⟩, True.intro⟩, step356393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178709 : Forces 13 101 12 [1,4,0,9,7,0,2,10,0,6,8,3] [] Required := by
  refine advance 6 8 ?_ step266655
  decide +kernel

theorem step111374 : Forces 13 101 11 [1,4,0,9,7,0,2,10,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step178709
  decide +kernel

theorem step111375 : Forces 13 101 11 [1,4,0,9,7,0,2,0,10,6,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step59008 : Forces 13 101 10 [1,4,0,9,7,0,2,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step111371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111372⟩, True.intro⟩, True.intro⟩, step111373⟩, True.intro⟩, step111374⟩, step111375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59009 : Forces 13 101 10 [1,4,0,0,7,9,2,0,0,6,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59010 : Forces 13 101 10 [1,4,0,0,7,0,2,9,0,6,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step111376 : Forces 13 101 11 [1,4,0,0,7,0,2,0,9,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111377 : Forces 13 101 11 [1,4,10,0,7,0,2,0,9,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111378 : Forces 13 101 11 [1,4,0,10,7,0,2,0,9,6,8,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step111379 : Forces 13 101 11 [1,4,0,0,7,10,2,0,9,6,8,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step111380 : Forces 13 101 11 [1,4,0,0,7,0,2,10,9,6,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step59011 : Forces 13 101 10 [1,4,0,0,7,0,2,0,9,6,8,3] [] Required := by
  refine splitGap ?_ step111376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111377⟩, step111378⟩, True.intro⟩, step111379⟩, True.intro⟩, step111380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27252 : Forces 13 101 9 [1,4,0,0,7,0,2,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step59006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59007⟩, step59008⟩, True.intro⟩, step59009⟩, True.intro⟩, step59010⟩, step59011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12442 : Forces 13 101 8 [1,4,0,0,7,0,2,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step27246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27247⟩, step27248⟩, True.intro⟩, step27249⟩, True.intro⟩, step27250⟩, step27251⟩, True.intro⟩, step27252⟩, True.intro⟩
  decide +kernel

theorem step27253 : Forces 13 101 9 [1,4,0,0,0,7,2,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step27254 : Forces 13 101 9 [1,4,8,0,0,7,2,0,0,6,0,3] [] Required := by
  refine priced 10001 [(408,p 0x64c5a8caa520e25062278a41852082902),(1021,p 0x64c5a8ba64a0e21061e58841842082102),(204,p 0xc98b51544841c7922106),(408,p 0x3262d455121071e2108)] ?_
  decide +kernel

theorem step111381 : Forces 13 101 11 [1,4,0,8,0,7,2,0,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step111382 : Forces 13 101 11 [1,4,10,8,0,7,2,0,0,6,0,3] [] Required := by
  refine priced 9998 [(135,p 0x3262d4659310714831320a41051872883942),(1216,p 0x64c5a8ca64a0e21061e3148),(338,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step111383 : Forces 13 101 11 [1,4,0,8,10,7,2,0,0,6,0,3] [] Required := by
  refine priced 4998 [(86,p 0x3262d4659310718830a4144a0844718838c2),(431,p 0xc98b5194c941c420c24418820c2),(259,p 0xc98b5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step111384 : Forces 13 101 11 [1,4,0,8,0,7,2,10,0,6,0,3] [] Required := by
  refine priced 9999 [(769,p 0x3262d464a4a0524e25262239482c418820c2),(257,p 0x19316a2a4a50252722394824418820c2),(512,p 0x19316a2a4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step111385 : Forces 13 101 11 [1,4,0,8,0,7,2,0,10,6,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a4a0e25061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step178710 : Forces 13 101 12 [1,4,0,8,0,7,2,0,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step178711 : Forces 13 101 12 [1,4,11,8,0,7,2,0,0,6,10,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step178712 : Forces 13 101 12 [1,4,0,8,11,7,2,0,0,6,10,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step178713 : Forces 13 101 12 [1,4,0,8,0,7,2,11,0,6,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step178714 : Forces 13 101 12 [1,4,0,8,0,7,2,0,11,6,10,3] [] Required := by
  refine priced 10003 [(417,p 0x2a520e250622394824418820c2),(833,p 0x264a0e21061e394824418820c2),(417,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step111386 : Forces 13 101 11 [1,4,0,8,0,7,2,0,0,6,10,3] [] Required := by
  refine splitGap ?_ step178710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178711⟩, True.intro⟩, step178712⟩, True.intro⟩, True.intro⟩, step178713⟩, step178714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59012 : Forces 13 101 10 [1,4,0,8,0,7,2,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step111381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111382⟩, True.intro⟩, step111383⟩, True.intro⟩, True.intro⟩, step111384⟩, step111385⟩, True.intro⟩, step111386⟩, True.intro⟩
  decide +kernel

theorem step27255 : Forces 13 101 9 [1,4,0,8,0,7,2,0,0,6,0,3] [] Required := by
  refine advance 5 7 ?_ step59012
  decide +kernel

theorem step27256 : Forces 13 101 9 [1,4,0,0,8,7,2,0,0,6,0,3] [] Required := by
  refine priced 9999 [(265,p 0x64c5a8cb2620e31061482913c718838c2),(158,p 0x64c5a8cb2620e29061282913c718838c2),(1217,p 0x19316a2a890838b1c318818c2),(371,p 0xb5ac2108)] ?_
  decide +kernel

theorem step27257 : Forces 13 101 9 [1,4,0,0,0,7,2,8,0,6,0,3] [] Required := by
  refine priced 10000 [(640,p 0x64c5a8c94940a49c4a4c44f24418820c2),(493,p 0x19316a2a52503cd24418820c2),(394,p 0x19316a2a4a503cd24318818c2),(542,p 0x64c5a852523491c318818c2),(443,p 0xb5ac2108)] ?_
  decide +kernel

theorem step27258 : Forces 13 101 9 [1,4,0,0,0,7,2,0,8,6,0,3] [] Required := by
  refine priced 10000 [(870,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(434,p 0x64c5a862d24c941c420c3cd24418820c2),(435,p 0x19316a22420e3c91c318818c2),(435,p 0xb5ac294a)] ?_
  decide +kernel

theorem step111387 : Forces 13 101 11 [1,4,0,0,0,7,2,0,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step111388 : Forces 13 101 11 [1,4,10,0,0,7,2,0,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step266656 : Forces 13 101 13 [1,4,0,10,0,7,2,0,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step266657 : Forces 13 101 13 [1,4,12,10,0,7,2,0,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step356394 : Forces 13 101 14 [1,4,0,10,12,7,2,0,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step356395 : Forces 13 101 14 [1,4,13,10,12,7,2,0,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356396 : Forces 13 101 14 [1,4,0,10,12,7,2,13,0,6,8,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step356397 : Forces 13 101 14 [1,4,0,10,12,7,2,0,13,6,8,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step266658 : Forces 13 101 13 [1,4,0,10,12,7,2,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step356394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356396⟩, step356397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266659 : Forces 13 101 13 [1,4,0,10,0,7,2,12,0,6,8,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step266660 : Forces 13 101 13 [1,4,0,10,0,7,2,0,12,6,8,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step178715 : Forces 13 101 12 [1,4,0,10,0,7,2,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step266656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266657⟩, True.intro⟩, step266658⟩, True.intro⟩, True.intro⟩, step266659⟩, step266660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111389 : Forces 13 101 11 [1,4,0,10,0,7,2,0,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step178715
  decide +kernel

theorem step111390 : Forces 13 101 11 [1,4,0,0,10,7,2,0,0,6,8,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step111391 : Forces 13 101 11 [1,4,0,0,0,7,2,10,0,6,8,3] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step111392 : Forces 13 101 11 [1,4,0,0,0,7,2,0,10,6,8,3] [] Required := by
  refine priced 10000 [(667,p 0x54a41c4a0c3cf24418820c2),(666,p 0x4c941c420c3cd24418820c2),(667,p 0x22420e3cb1c318818c2)] ?_
  decide +kernel

theorem step59013 : Forces 13 101 10 [1,4,0,0,0,7,2,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step111387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111388⟩, step111389⟩, step111390⟩, True.intro⟩, True.intro⟩, step111391⟩, step111392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27259 : Forces 13 101 9 [1,4,0,0,0,7,2,0,0,6,8,3] [] Required := by
  refine advance 5 7 ?_ step59013
  decide +kernel

theorem step12443 : Forces 13 101 8 [1,4,0,0,0,7,2,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step27253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27254⟩, step27255⟩, step27256⟩, True.intro⟩, True.intro⟩, step27257⟩, step27258⟩, True.intro⟩, step27259⟩, True.intro⟩
  decide +kernel

theorem step27260 : Forces 13 101 9 [1,4,0,0,0,0,2,7,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step27261 : Forces 13 101 9 [1,4,8,0,0,0,2,7,0,6,0,3] [] Required := by
  refine priced 10000 [(694,p 0x64c5a8b94940a49c8a258a41852082902),(695,p 0x64c5a8a94940a49c8a258841842082102),(833,p 0xc98b5094a47962108),(139,p 0x325ad42529162108)] ?_
  decide +kernel

theorem step111393 : Forces 13 101 11 [1,4,0,8,0,0,2,7,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step111394 : Forces 13 101 11 [1,4,10,8,0,0,2,7,0,6,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948)] ?_
  decide +kernel

theorem step111395 : Forces 13 101 11 [1,4,0,8,10,0,2,7,0,6,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111396 : Forces 13 101 11 [1,4,0,8,0,10,2,7,0,6,0,3] [] Required := by
  refine priced 9999 [(769,p 0x3262d464a4a0524e25262239482c418820c2),(257,p 0x19316a2a4a50252722394824418820c2),(512,p 0x19316a2a4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step111397 : Forces 13 101 11 [1,4,0,8,0,0,2,7,10,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step178716 : Forces 13 101 12 [1,4,0,8,0,0,2,7,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step178717 : Forces 13 101 12 [1,4,11,8,0,0,2,7,0,6,10,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step178718 : Forces 13 101 12 [1,4,0,8,11,0,2,7,0,6,10,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step178719 : Forces 13 101 12 [1,4,0,8,0,11,2,7,0,6,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step178720 : Forces 13 101 12 [1,4,0,8,0,0,2,7,11,6,10,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111398 : Forces 13 101 11 [1,4,0,8,0,0,2,7,0,6,10,3] [] Required := by
  refine splitGap ?_ step178716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178717⟩, True.intro⟩, step178718⟩, step178719⟩, True.intro⟩, True.intro⟩, step178720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59014 : Forces 13 101 10 [1,4,0,8,0,0,2,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step111393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111394⟩, True.intro⟩, step111395⟩, step111396⟩, True.intro⟩, True.intro⟩, step111397⟩, True.intro⟩, step111398⟩, True.intro⟩
  decide +kernel

theorem step27262 : Forces 13 101 9 [1,4,0,8,0,0,2,7,0,6,0,3] [] Required := by
  refine advance 6 8 ?_ step59014
  decide +kernel

theorem step111399 : Forces 13 101 11 [1,4,0,0,8,0,2,7,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178721 : Forces 13 101 12 [1,4,10,0,8,0,2,7,0,6,0,3] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step178722 : Forces 13 101 12 [1,4,10,11,8,0,2,7,0,6,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d464a4a0524e4483143988),(294,p 0x3262d454a4a0524e4483143988),(589,p 0x19316a2a5250292722398a)] ?_
  decide +kernel

theorem step178723 : Forces 13 101 12 [1,4,10,0,8,11,2,7,0,6,0,3] [] Required := by
  refine priced 10006 [(417,p 0x19316a326250312718930a49489041872083902),(1250,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step178724 : Forces 13 101 12 [1,4,10,0,8,0,2,7,11,6,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step178725 : Forces 13 101 12 [1,4,10,0,8,0,2,7,0,6,11,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step111400 : Forces 13 101 11 [1,4,10,0,8,0,2,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step178721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178722⟩, True.intro⟩, step178723⟩, True.intro⟩, True.intro⟩, step178724⟩, True.intro⟩, step178725⟩, True.intro⟩
  decide +kernel

theorem step111401 : Forces 13 101 11 [1,4,0,10,8,0,2,7,0,6,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111402 : Forces 13 101 11 [1,4,0,0,8,10,2,7,0,6,0,3] [] Required := by
  refine priced 10005 [(320,p 0x3262d464c4a0624e312614929344818840c2),(91,p 0x3262d464c4a0624e31261492912c518828c2),(1142,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step111403 : Forces 13 101 11 [1,4,0,0,8,0,2,7,10,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step178726 : Forces 13 101 12 [1,4,0,0,8,0,2,7,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178727 : Forces 13 101 12 [1,4,11,0,8,0,2,7,0,6,10,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step178728 : Forces 13 101 12 [1,4,0,11,8,0,2,7,0,6,10,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step178729 : Forces 13 101 12 [1,4,0,0,8,11,2,7,0,6,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step178730 : Forces 13 101 12 [1,4,0,0,8,0,2,7,11,6,10,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111404 : Forces 13 101 11 [1,4,0,0,8,0,2,7,0,6,10,3] [] Required := by
  refine splitGap ?_ step178726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178727⟩, step178728⟩, True.intro⟩, step178729⟩, True.intro⟩, True.intro⟩, step178730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59015 : Forces 13 101 10 [1,4,0,0,8,0,2,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step111399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111400⟩, step111401⟩, True.intro⟩, step111402⟩, True.intro⟩, True.intro⟩, step111403⟩, True.intro⟩, step111404⟩, True.intro⟩
  decide +kernel

theorem step27263 : Forces 13 101 9 [1,4,0,0,8,0,2,7,0,6,0,3] [] Required := by
  refine advance 6 8 ?_ step59015
  decide +kernel

theorem step27264 : Forces 13 101 9 [1,4,0,0,0,8,2,7,0,6,0,3] [] Required := by
  refine priced 10002 [(41,p 0x64c5a8c98940a49c524c44f24418820c2),(1143,p 0x64c5a8b94940949c4a4c44f24418820c2),(326,p 0x19316a2a4a5034924318818c2),(531,p 0x64c5a84a523491c318818c2),(530,p 0xb5ac2108)] ?_
  decide +kernel

theorem step27265 : Forces 13 101 9 [1,4,0,0,0,0,2,7,8,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step111405 : Forces 13 101 11 [1,4,0,0,0,0,2,7,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step111406 : Forces 13 101 11 [1,4,10,0,0,0,2,7,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step266661 : Forces 13 101 13 [1,4,0,10,0,0,2,7,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step266662 : Forces 13 101 13 [1,4,12,10,0,0,2,7,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step356398 : Forces 13 101 14 [1,4,0,10,12,0,2,7,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356399 : Forces 13 101 14 [1,4,13,10,12,0,2,7,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356400 : Forces 13 101 14 [1,4,0,10,12,13,2,7,0,6,8,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step356401 : Forces 13 101 14 [1,4,0,10,12,0,2,7,13,6,8,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step266663 : Forces 13 101 13 [1,4,0,10,12,0,2,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step356398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356399⟩, True.intro⟩, True.intro⟩, step356400⟩, True.intro⟩, True.intro⟩, step356401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266664 : Forces 13 101 13 [1,4,0,10,0,12,2,7,0,6,8,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step266665 : Forces 13 101 13 [1,4,0,10,0,0,2,7,12,6,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step178731 : Forces 13 101 12 [1,4,0,10,0,0,2,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step266661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266662⟩, True.intro⟩, step266663⟩, step266664⟩, True.intro⟩, True.intro⟩, step266665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111407 : Forces 13 101 11 [1,4,0,10,0,0,2,7,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step178731
  decide +kernel

theorem step266666 : Forces 13 101 13 [1,4,0,0,10,0,2,7,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266667 : Forces 13 101 13 [1,4,12,0,10,0,2,7,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step356402 : Forces 13 101 14 [1,4,0,12,10,0,2,7,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356403 : Forces 13 101 14 [1,4,13,12,10,0,2,7,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356404 : Forces 13 101 14 [1,4,0,12,10,13,2,7,0,6,8,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step356405 : Forces 13 101 14 [1,4,0,12,10,0,2,7,13,6,8,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step266668 : Forces 13 101 13 [1,4,0,12,10,0,2,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step356402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356403⟩, True.intro⟩, True.intro⟩, step356404⟩, True.intro⟩, True.intro⟩, step356405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266669 : Forces 13 101 13 [1,4,0,0,10,12,2,7,0,6,8,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step266670 : Forces 13 101 13 [1,4,0,0,10,0,2,7,12,6,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step178732 : Forces 13 101 12 [1,4,0,0,10,0,2,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step266666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266667⟩, step266668⟩, True.intro⟩, step266669⟩, True.intro⟩, True.intro⟩, step266670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111408 : Forces 13 101 11 [1,4,0,0,10,0,2,7,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step178732
  decide +kernel

theorem step111409 : Forces 13 101 11 [1,4,0,0,0,10,2,7,0,6,8,3] [] Required := by
  refine priced 9997 [(571,p 0xc98940c49c524c44f2c418820c2),(2000,p 0x4a522c91c318818c2),(3429,p 0x162108)] ?_
  decide +kernel

theorem step111410 : Forces 13 101 11 [1,4,0,0,0,0,2,7,10,6,8,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step59016 : Forces 13 101 10 [1,4,0,0,0,0,2,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step111405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111406⟩, step111407⟩, step111408⟩, step111409⟩, True.intro⟩, True.intro⟩, step111410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27266 : Forces 13 101 9 [1,4,0,0,0,0,2,7,0,6,8,3] [] Required := by
  refine advance 6 8 ?_ step59016
  decide +kernel

theorem step12444 : Forces 13 101 8 [1,4,0,0,0,0,2,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step27260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27261⟩, step27262⟩, step27263⟩, step27264⟩, True.intro⟩, True.intro⟩, step27265⟩, True.intro⟩, step27266⟩, True.intro⟩
  decide +kernel

theorem step27267 : Forces 13 101 9 [1,4,0,0,0,0,2,0,7,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27268 : Forces 13 101 9 [1,4,8,0,0,0,2,0,7,6,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step27269 : Forces 13 101 9 [1,4,0,8,0,0,2,0,7,6,0,3] [] Required := by
  refine priced 10003 [(476,p 0x64c5a862d254a41c89e39482c518828c2),(953,p 0x64c5a862d254a41c89e394824418820c2)] ?_
  decide +kernel

theorem step59017 : Forces 13 101 10 [1,4,0,0,8,0,2,0,7,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59018 : Forces 13 101 10 [1,4,9,0,8,0,2,0,7,6,0,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step59019 : Forces 13 101 10 [1,4,0,9,8,0,2,0,7,6,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e4c831439882c518828c2),(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step59020 : Forces 13 101 10 [1,4,0,0,8,9,2,0,7,6,0,3] [] Required := by
  refine priced 10000 [(455,p 0x3262d431692a520e250610828f2c518828c2),(454,p 0x3262d431692a520e250610828f2c418820c2),(909,p 0xc98b50b5a4890838b1c318818c2)] ?_
  decide +kernel

theorem step59021 : Forces 13 101 10 [1,4,0,0,8,0,2,9,7,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step59022 : Forces 13 101 10 [1,4,0,0,8,0,2,0,7,6,9,3] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27270 : Forces 13 101 9 [1,4,0,0,8,0,2,0,7,6,0,3] [] Required := by
  refine splitGap ?_ step59017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59018⟩, step59019⟩, True.intro⟩, step59020⟩, True.intro⟩, step59021⟩, True.intro⟩, True.intro⟩, step59022⟩, True.intro⟩
  decide +kernel

theorem step27271 : Forces 13 101 9 [1,4,0,0,0,8,2,0,7,6,0,3] [] Required := by
  refine priced 10000 [(870,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(434,p 0x64c5a862d24c941c420c3cd24418820c2),(435,p 0x19316a22420e3c91c318818c2),(435,p 0xb5ac294a)] ?_
  decide +kernel

theorem step27272 : Forces 13 101 9 [1,4,0,0,0,0,2,8,7,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step27273 : Forces 13 101 9 [1,4,0,0,0,0,2,0,7,6,8,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12445 : Forces 13 101 8 [1,4,0,0,0,0,2,0,7,6,0,3] [] Required := by
  refine splitGap ?_ step27267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27268⟩, step27269⟩, step27270⟩, step27271⟩, True.intro⟩, step27272⟩, True.intro⟩, True.intro⟩, step27273⟩, True.intro⟩
  decide +kernel

end Pure13L101
