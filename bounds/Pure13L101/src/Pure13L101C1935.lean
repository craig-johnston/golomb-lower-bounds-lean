import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46465 : Forces 13 101 9 [3,1,0,7,6,0,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step46466 : Forces 13 101 9 [3,1,8,7,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step46467 : Forces 13 101 9 [3,1,0,7,6,8,5,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step46468 : Forces 13 101 9 [3,1,0,7,6,0,5,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step46469 : Forces 13 101 9 [3,1,0,7,6,0,5,0,8,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step46470 : Forces 13 101 9 [3,1,0,7,6,0,5,0,0,8,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e4c831441882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(278,p 0x18b5894a4318c),(278,p 0xc5ac318c)] ?_
  decide +kernel

theorem step95327 : Forces 13 101 10 [3,1,0,7,6,0,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95328 : Forces 13 101 10 [3,1,9,7,6,0,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95329 : Forces 13 101 10 [3,1,0,7,6,9,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(417,p 0x1965931071483094144a083c718838c2),(416,p 0xcb2a928388418420a2c518828c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step95330 : Forces 13 101 10 [3,1,0,7,6,0,5,9,0,0,8,2] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964a4a0524e44831441882c518828c2),(222,p 0x1964a4a0524e44831439882c518828c2),(222,p 0x1964a4a04a4e44831439882c518828c2),(445,p 0x5294)] ?_
  decide +kernel

theorem step95331 : Forces 13 101 10 [3,1,0,7,6,0,5,0,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831439882c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step244188 : Forces 13 101 12 [3,1,0,7,6,0,5,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244189 : Forces 13 101 12 [3,1,11,7,6,0,5,0,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step244190 : Forces 13 101 12 [3,1,0,7,6,11,5,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step244191 : Forces 13 101 12 [3,1,0,7,6,0,5,11,0,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x64b4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step340079 : Forces 13 101 13 [3,1,0,7,6,0,5,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340080 : Forces 13 101 13 [3,1,12,7,6,0,5,0,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step340081 : Forces 13 101 13 [3,1,0,7,6,12,5,0,11,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step340082 : Forces 13 101 13 [3,1,0,7,6,0,5,12,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244192 : Forces 13 101 12 [3,1,0,7,6,0,5,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step340079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340080⟩, True.intro⟩, True.intro⟩, step340081⟩, True.intro⟩, step340082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159853 : Forces 13 101 11 [3,1,0,7,6,0,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step244188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244189⟩, True.intro⟩, True.intro⟩, step244190⟩, True.intro⟩, step244191⟩, step244192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95332 : Forces 13 101 10 [3,1,0,7,6,0,5,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159853
  decide +kernel

theorem step46471 : Forces 13 101 9 [3,1,0,7,6,0,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step95327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95328⟩, True.intro⟩, True.intro⟩, step95329⟩, True.intro⟩, step95330⟩, step95331⟩, step95332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20357 : Forces 13 101 8 [3,1,0,7,6,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46466⟩, True.intro⟩, True.intro⟩, step46467⟩, True.intro⟩, step46468⟩, step46469⟩, step46470⟩, step46471⟩, True.intro⟩
  decide +kernel

theorem step46472 : Forces 13 101 9 [3,1,0,0,6,7,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step46473 : Forces 13 101 9 [3,1,8,0,6,7,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step46474 : Forces 13 101 9 [3,1,0,8,6,7,5,0,0,0,0,2] [] Required := by
  refine priced 33 [(1,p 0x659659290714830941442083c718838c2),(3,p 0x196594c941c420c24418820c2),(2,p 0xcaa9a2420e)] ?_
  decide +kernel

theorem step46475 : Forces 13 101 9 [3,1,0,0,6,7,5,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step95333 : Forces 13 101 10 [3,1,0,0,6,7,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step95334 : Forces 13 101 10 [3,1,9,0,6,7,5,0,8,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step95335 : Forces 13 101 10 [3,1,0,9,6,7,5,0,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step95336 : Forces 13 101 10 [3,1,0,0,6,7,5,9,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step95337 : Forces 13 101 10 [3,1,0,0,6,7,5,0,8,9,0,2] [] Required := by
  refine priced 10002 [(342,p 0x3262d4316932620e29061482933c718838c2),(85,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x64c5a8990838d1c318818c2),(513,p 0x64c5a8990838b1c318818c2),(513,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step159854 : Forces 13 101 11 [3,1,0,0,6,7,5,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step159855 : Forces 13 101 11 [3,1,10,0,6,7,5,0,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159856 : Forces 13 101 11 [3,1,0,10,6,7,5,0,8,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a4992907128309414420834618830c2),(277,p 0x64c524c928389418420a34618830c2),(1945,p 0x5294)] ?_
  decide +kernel

theorem step159857 : Forces 13 101 11 [3,1,0,0,6,7,5,10,8,0,9,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step159858 : Forces 13 101 11 [3,1,0,0,6,7,5,0,8,10,9,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step95338 : Forces 13 101 10 [3,1,0,0,6,7,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step159854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159855⟩, step159856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159857⟩, True.intro⟩, step159858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46476 : Forces 13 101 9 [3,1,0,0,6,7,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step95333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95334⟩, step95335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95336⟩, True.intro⟩, step95337⟩, step95338⟩, True.intro⟩
  decide +kernel

theorem step46477 : Forces 13 101 9 [3,1,0,0,6,7,5,0,0,8,0,2] [] Required := by
  refine priced 10000 [(351,p 0x64c5a8cb2620e2d061482913c718838c2),(175,p 0x3262d4655250710830f24418820c2),(176,p 0x19316a2e990838d1c318818c2),(175,p 0x19316a2a890838d1c318818c2),(877,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step95339 : Forces 13 101 10 [3,1,0,0,6,7,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step95340 : Forces 13 101 10 [3,1,9,0,6,7,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95341 : Forces 13 101 10 [3,1,0,9,6,7,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(417,p 0x1965931071483094144a083c718838c2),(416,p 0xcb2a928388418420a2c518828c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step95342 : Forces 13 101 10 [3,1,0,0,6,7,5,9,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x655252812938d1c318818c2),(1666,p 0x2e992940d1c318818c2)] ?_
  decide +kernel

theorem step244193 : Forces 13 101 12 [3,1,0,0,6,7,5,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244194 : Forces 13 101 12 [3,1,11,0,6,7,5,0,9,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step244195 : Forces 13 101 12 [3,1,0,11,6,7,5,0,9,0,8,2] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step244196 : Forces 13 101 12 [3,1,0,0,6,7,5,11,9,0,8,2] [] Required := by
  refine priced 10002 [(889,p 0x3262922d4814a38f2c518828c2),(444,p 0xc94a48b1c318818c2),(223,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step244197 : Forces 13 101 12 [3,1,0,0,6,7,5,0,9,11,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step159859 : Forces 13 101 11 [3,1,0,0,6,7,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step244193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244194⟩, step244195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244196⟩, True.intro⟩, step244197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95343 : Forces 13 101 10 [3,1,0,0,6,7,5,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159859
  decide +kernel

theorem step95344 : Forces 13 101 10 [3,1,0,0,6,7,5,0,0,9,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step46478 : Forces 13 101 9 [3,1,0,0,6,7,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step95339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95340⟩, step95341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95342⟩, step95343⟩, step95344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20358 : Forces 13 101 8 [3,1,0,0,6,7,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46473⟩, step46474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46475⟩, step46476⟩, step46477⟩, step46478⟩, True.intro⟩
  decide +kernel

theorem step46479 : Forces 13 101 9 [3,1,0,0,6,0,5,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step46480 : Forces 13 101 9 [3,1,8,0,6,0,5,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step46481 : Forces 13 101 9 [3,1,0,8,6,0,5,7,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step46482 : Forces 13 101 9 [3,1,0,0,6,8,5,7,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46483 : Forces 13 101 9 [3,1,0,0,6,0,5,7,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step95345 : Forces 13 101 10 [3,1,0,0,6,0,5,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95346 : Forces 13 101 10 [3,1,9,0,6,0,5,7,0,8,0,2] [] Required := by
  refine priced 10000 [(1000,p 0x3262d464a4a0524e44831468a41852082902),(333,p 0x19316a2a4a503c73142908),(334,p 0x64c5a84a523c63142108),(666,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step95347 : Forces 13 101 10 [3,1,0,9,6,0,5,7,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95348 : Forces 13 101 10 [3,1,0,0,6,9,5,7,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95349 : Forces 13 101 10 [3,1,0,0,6,0,5,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step159860 : Forces 13 101 11 [3,1,0,0,6,0,5,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step159861 : Forces 13 101 11 [3,1,10,0,6,0,5,7,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step399102 : Forces 13 101 14 [3,1,0,10,6,0,5,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399103 : Forces 13 101 14 [3,1,13,10,6,0,5,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399104 : Forces 13 101 14 [3,1,0,10,6,13,5,7,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step399105 : Forces 13 101 14 [3,1,0,10,6,0,5,7,13,8,9,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step340083 : Forces 13 101 13 [3,1,0,10,6,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step399102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399103⟩, True.intro⟩, True.intro⟩, step399104⟩, True.intro⟩, True.intro⟩, step399105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244198 : Forces 13 101 12 [3,1,0,10,6,0,5,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step340083
  decide +kernel

theorem step159862 : Forces 13 101 11 [3,1,0,10,6,0,5,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step244198
  decide +kernel

theorem step159863 : Forces 13 101 11 [3,1,0,0,6,10,5,7,0,8,9,2] [] Required := by
  refine priced 9999 [(159,p 0x64c4a0624e312614929344818840c2),(317,p 0x64c4a0624e292612929134618830c2),(1111,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step159864 : Forces 13 101 11 [3,1,0,0,6,0,5,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step95350 : Forces 13 101 10 [3,1,0,0,6,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step159860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159861⟩, step159862⟩, True.intro⟩, step159863⟩, True.intro⟩, True.intro⟩, step159864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46484 : Forces 13 101 9 [3,1,0,0,6,0,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step95345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95346⟩, step95347⟩, True.intro⟩, step95348⟩, True.intro⟩, True.intro⟩, step95349⟩, True.intro⟩, step95350⟩, True.intro⟩
  decide +kernel

theorem step95351 : Forces 13 101 10 [3,1,0,0,6,0,5,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95352 : Forces 13 101 10 [3,1,9,0,6,0,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95353 : Forces 13 101 10 [3,1,0,9,6,0,5,7,0,0,8,2] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964a4a0524e44831441882c518828c2),(222,p 0x1964a4a0524e44831439882c518828c2),(222,p 0x1964a4a04a4e44831439882c518828c2),(445,p 0x5294)] ?_
  decide +kernel

theorem step95354 : Forces 13 101 10 [3,1,0,0,6,9,5,7,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x655252812938d1c318818c2),(1666,p 0x2e992940d1c318818c2)] ?_
  decide +kernel

theorem step95355 : Forces 13 101 10 [3,1,0,0,6,0,5,7,9,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step244199 : Forces 13 101 12 [3,1,0,0,6,0,5,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step244200 : Forces 13 101 12 [3,1,11,0,6,0,5,7,0,9,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step244201 : Forces 13 101 12 [3,1,0,11,6,0,5,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step244202 : Forces 13 101 12 [3,1,0,0,6,11,5,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step244203 : Forces 13 101 12 [3,1,0,0,6,0,5,7,11,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step159865 : Forces 13 101 11 [3,1,0,0,6,0,5,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step244199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244200⟩, step244201⟩, True.intro⟩, step244202⟩, True.intro⟩, True.intro⟩, step244203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95356 : Forces 13 101 10 [3,1,0,0,6,0,5,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159865
  decide +kernel

theorem step46485 : Forces 13 101 9 [3,1,0,0,6,0,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step95351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95352⟩, step95353⟩, True.intro⟩, step95354⟩, True.intro⟩, True.intro⟩, step95355⟩, step95356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20359 : Forces 13 101 8 [3,1,0,0,6,0,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step46479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46480⟩, step46481⟩, True.intro⟩, step46482⟩, True.intro⟩, True.intro⟩, step46483⟩, step46484⟩, step46485⟩, True.intro⟩
  decide +kernel

theorem step46486 : Forces 13 101 9 [3,1,0,0,6,0,5,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step159866 : Forces 13 101 11 [3,1,8,0,6,0,5,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step159867 : Forces 13 101 11 [3,1,8,10,6,0,5,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step159868 : Forces 13 101 11 [3,1,8,0,6,10,5,0,7,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a495290712830941478c41862082902),(1429,p 0x32a94a4884202108),(1428,p 0x64a5284210)] ?_
  decide +kernel

theorem step159869 : Forces 13 101 11 [3,1,8,0,6,0,5,10,7,0,0,2] [] Required := by
  refine priced 10000 [(227,p 0x32c98a48c520528e4c931468a41852082902),(682,p 0x32c98a48a520528e4c831468a41852082902),(227,p 0xcaa52923c63142108),(1591,p 0xc94a5063182108),(228,p 0x64a528318c)] ?_
  decide +kernel

theorem step159870 : Forces 13 101 11 [3,1,8,0,6,0,5,0,7,10,0,2] [] Required := by
  refine priced 9998 [(882,p 0x3262d431692a520e4c831468a41852082902),(294,p 0x3262d431692a4a0e44731458a41852082102),(295,p 0x18b588420318c),(1176,p 0xc5ac318c)] ?_
  decide +kernel

theorem step159871 : Forces 13 101 11 [3,1,8,0,6,0,5,0,7,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step95357 : Forces 13 101 10 [3,1,8,0,6,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step159866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159867⟩, True.intro⟩, step159868⟩, True.intro⟩, step159869⟩, True.intro⟩, step159870⟩, step159871⟩, True.intro⟩
  decide +kernel

theorem step46487 : Forces 13 101 9 [3,1,8,0,6,0,5,0,7,0,0,2] [] Required := by
  refine advance 1 3 ?_ step95357
  decide +kernel

theorem step46488 : Forces 13 101 9 [3,1,0,8,6,0,5,0,7,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step95358 : Forces 13 101 10 [3,1,0,0,6,8,5,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step95359 : Forces 13 101 10 [3,1,9,0,6,8,5,0,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step95360 : Forces 13 101 10 [3,1,0,9,6,8,5,0,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step95361 : Forces 13 101 10 [3,1,0,0,6,8,5,9,7,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step159872 : Forces 13 101 11 [3,1,0,0,6,8,5,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step159873 : Forces 13 101 11 [3,1,10,0,6,8,5,0,7,9,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step159874 : Forces 13 101 11 [3,1,0,10,6,8,5,0,7,9,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step159875 : Forces 13 101 11 [3,1,0,0,6,8,5,10,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step159876 : Forces 13 101 11 [3,1,0,0,6,8,5,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step95362 : Forces 13 101 10 [3,1,0,0,6,8,5,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step159872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159873⟩, step159874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159875⟩, True.intro⟩, True.intro⟩, step159876⟩, True.intro⟩
  decide +kernel

theorem step159877 : Forces 13 101 11 [3,1,0,0,6,8,5,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step159878 : Forces 13 101 11 [3,1,10,0,6,8,5,0,7,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159879 : Forces 13 101 11 [3,1,0,10,6,8,5,0,7,0,9,2] [] Required := by
  refine priced 8 [(1,p 0x64c524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step159880 : Forces 13 101 11 [3,1,0,0,6,8,5,10,7,0,9,2] [] Required := by
  refine priced 9999 [(159,p 0xc98a48c520628e314614a29344818840c2),(317,p 0x64c5246290314714a31134618830c2),(1111,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step159881 : Forces 13 101 11 [3,1,0,0,6,8,5,0,7,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step95363 : Forces 13 101 10 [3,1,0,0,6,8,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step159877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159878⟩, step159879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159880⟩, True.intro⟩, step159881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46489 : Forces 13 101 9 [3,1,0,0,6,8,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step95358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95359⟩, step95360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95361⟩, True.intro⟩, step95362⟩, step95363⟩, True.intro⟩
  decide +kernel

theorem step46490 : Forces 13 101 9 [3,1,0,0,6,0,5,8,7,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step95364 : Forces 13 101 10 [3,1,0,0,6,0,5,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244204 : Forces 13 101 12 [3,1,9,0,6,0,5,0,7,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step244205 : Forces 13 101 12 [3,1,9,11,6,0,5,0,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step244206 : Forces 13 101 12 [3,1,9,0,6,11,5,0,7,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b495290712830841478a41852082902),(715,p 0x3262d44c841c2908),(1428,p 0x18b5884202108)] ?_
  decide +kernel

theorem step244207 : Forces 13 101 12 [3,1,9,0,6,0,5,11,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step244208 : Forces 13 101 12 [3,1,9,0,6,0,5,0,7,8,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step159882 : Forces 13 101 11 [3,1,9,0,6,0,5,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step244204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step244205⟩, True.intro⟩, step244206⟩, True.intro⟩, step244207⟩, True.intro⟩, True.intro⟩, step244208⟩, True.intro⟩
  decide +kernel

theorem step95365 : Forces 13 101 10 [3,1,9,0,6,0,5,0,7,8,0,2] [] Required := by
  refine advance 1 3 ?_ step159882
  decide +kernel

theorem step95366 : Forces 13 101 10 [3,1,0,9,6,0,5,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step95367 : Forces 13 101 10 [3,1,0,0,6,9,5,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step95368 : Forces 13 101 10 [3,1,0,0,6,0,5,9,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step159883 : Forces 13 101 11 [3,1,0,0,6,0,5,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step159884 : Forces 13 101 11 [3,1,10,0,6,0,5,0,7,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step340084 : Forces 13 101 13 [3,1,0,10,6,0,5,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340085 : Forces 13 101 13 [3,1,12,10,6,0,5,0,7,8,9,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step340086 : Forces 13 101 13 [3,1,0,10,6,12,5,0,7,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step340087 : Forces 13 101 13 [3,1,0,10,6,0,5,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step244209 : Forces 13 101 12 [3,1,0,10,6,0,5,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step340084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340085⟩, True.intro⟩, True.intro⟩, step340086⟩, True.intro⟩, step340087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159885 : Forces 13 101 11 [3,1,0,10,6,0,5,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step244209
  decide +kernel

theorem step159886 : Forces 13 101 11 [3,1,0,0,6,10,5,0,7,8,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step159887 : Forces 13 101 11 [3,1,0,0,6,0,5,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step95369 : Forces 13 101 10 [3,1,0,0,6,0,5,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step159883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159884⟩, step159885⟩, True.intro⟩, step159886⟩, True.intro⟩, step159887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46491 : Forces 13 101 9 [3,1,0,0,6,0,5,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step95364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95365⟩, step95366⟩, True.intro⟩, step95367⟩, True.intro⟩, step95368⟩, True.intro⟩, True.intro⟩, step95369⟩, True.intro⟩
  decide +kernel

theorem step95370 : Forces 13 101 10 [3,1,0,0,6,0,5,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95371 : Forces 13 101 10 [3,1,9,0,6,0,5,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step244210 : Forces 13 101 12 [3,1,0,9,6,0,5,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244211 : Forces 13 101 12 [3,1,11,9,6,0,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step340088 : Forces 13 101 13 [3,1,0,9,6,11,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340089 : Forces 13 101 13 [3,1,12,9,6,11,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340090 : Forces 13 101 13 [3,1,0,9,6,11,5,12,7,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step340091 : Forces 13 101 13 [3,1,0,9,6,11,5,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step244212 : Forces 13 101 12 [3,1,0,9,6,11,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step340088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340090⟩, True.intro⟩, step340091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244213 : Forces 13 101 12 [3,1,0,9,6,0,5,11,7,0,8,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step340092 : Forces 13 101 13 [3,1,0,9,6,0,5,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340093 : Forces 13 101 13 [3,1,12,9,6,0,5,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step340094 : Forces 13 101 13 [3,1,0,9,6,12,5,0,7,11,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step340095 : Forces 13 101 13 [3,1,0,9,6,0,5,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step244214 : Forces 13 101 12 [3,1,0,9,6,0,5,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step340092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340093⟩, True.intro⟩, True.intro⟩, step340094⟩, True.intro⟩, step340095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159888 : Forces 13 101 11 [3,1,0,9,6,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step244210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244211⟩, True.intro⟩, True.intro⟩, step244212⟩, True.intro⟩, step244213⟩, True.intro⟩, step244214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95372 : Forces 13 101 10 [3,1,0,9,6,0,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159888
  decide +kernel

theorem step244215 : Forces 13 101 12 [3,1,0,0,6,9,5,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244216 : Forces 13 101 12 [3,1,11,0,6,9,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step340096 : Forces 13 101 13 [3,1,0,11,6,9,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340097 : Forces 13 101 13 [3,1,12,11,6,9,5,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step340098 : Forces 13 101 13 [3,1,0,11,6,9,5,12,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step340099 : Forces 13 101 13 [3,1,0,11,6,9,5,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step244217 : Forces 13 101 12 [3,1,0,11,6,9,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step340096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340098⟩, True.intro⟩, step340099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244218 : Forces 13 101 12 [3,1,0,0,6,9,5,11,7,0,8,2] [] Required := by
  refine priced 10002 [(889,p 0x3262922d4814a38f2c518828c2),(444,p 0xc94a48b1c318818c2),(223,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step340100 : Forces 13 101 13 [3,1,0,0,6,9,5,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step340101 : Forces 13 101 13 [3,1,12,0,6,9,5,0,7,11,8,2] [] Required := by
  refine priced 10001 [(1429,p 0x132107162106),(1428,p 0x4c841c2908),(1429,p 0x84202908)] ?_
  decide +kernel

theorem step340102 : Forces 13 101 13 [3,1,0,12,6,9,5,0,7,11,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step340103 : Forces 13 101 13 [3,1,0,0,6,9,5,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step244219 : Forces 13 101 12 [3,1,0,0,6,9,5,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step340100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340101⟩, step340102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159889 : Forces 13 101 11 [3,1,0,0,6,9,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step244215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244216⟩, step244217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244218⟩, True.intro⟩, step244219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95373 : Forces 13 101 10 [3,1,0,0,6,9,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159889
  decide +kernel

theorem step95374 : Forces 13 101 10 [3,1,0,0,6,0,5,9,7,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step244220 : Forces 13 101 12 [3,1,0,0,6,0,5,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244221 : Forces 13 101 12 [3,1,11,0,6,0,5,0,7,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x1321071e398a2c420c2104),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step244222 : Forces 13 101 12 [3,1,0,11,6,0,5,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step244223 : Forces 13 101 12 [3,1,0,0,6,11,5,0,7,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step244224 : Forces 13 101 12 [3,1,0,0,6,0,5,11,7,9,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step159890 : Forces 13 101 11 [3,1,0,0,6,0,5,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step244220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244221⟩, step244222⟩, True.intro⟩, step244223⟩, True.intro⟩, step244224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95375 : Forces 13 101 10 [3,1,0,0,6,0,5,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159890
  decide +kernel

theorem step46492 : Forces 13 101 9 [3,1,0,0,6,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step95370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95371⟩, step95372⟩, True.intro⟩, step95373⟩, True.intro⟩, step95374⟩, True.intro⟩, step95375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20360 : Forces 13 101 8 [3,1,0,0,6,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step46486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46487⟩, step46488⟩, True.intro⟩, step46489⟩, True.intro⟩, step46490⟩, True.intro⟩, step46491⟩, step46492⟩, True.intro⟩
  decide +kernel

end Pure13L101
