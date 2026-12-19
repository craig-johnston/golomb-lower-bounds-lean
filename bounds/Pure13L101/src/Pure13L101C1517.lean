import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8700 : Forces 13 101 7 [1,0,0,0,0,0,4,0,0,3,5,2] [6] Required := by
  refine priced 18 [(1,p 0x65925072689e5962882),(1,p 0x65325072279a4922082),(1,p 0x4d321071e69638e1882)] ?_
  decide +kernel

theorem step8701 : Forces 13 101 7 [1,6,0,0,0,0,4,0,0,3,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step85968 : Forces 13 101 10 [1,0,6,0,0,0,4,0,0,3,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step85969 : Forces 13 101 10 [1,9,6,0,0,0,4,0,0,3,5,2] [] Required := by
  refine collision 0 2 9 12 10 ?_
  decide +kernel

theorem step85970 : Forces 13 101 10 [1,0,6,9,0,0,4,0,0,3,5,2] [] Required := by
  refine priced 10002 [(357,p 0x1964c41caa239481ca3162882),(179,p 0x1964c41c8a239481ca3162882),(1071,p 0xaa2420e3cd14a40e1882),(357,p 0x2a890838f14a50e1882)] ?_
  decide +kernel

theorem step85971 : Forces 13 101 10 [1,0,6,0,9,0,4,0,0,3,5,2] [] Required := by
  refine priced 10002 [(417,p 0x1964c41c990628f1883162882),(416,p 0x194c841c88e628b14830e1882),(1250,p 0x1544841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step85972 : Forces 13 101 10 [1,0,6,0,0,9,4,0,0,3,5,2] [] Required := by
  refine priced 9998 [(312,p 0x1964c41c520c44f1c83162882),(1251,p 0x1944841c420c3cb10830e1882),(312,p 0xaa2420e34910830e1882),(625,p 0x22420e2c910830a1082)] ?_
  decide +kernel

theorem step85973 : Forces 13 101 10 [1,0,6,0,0,0,4,9,0,3,5,2] [] Required := by
  refine priced 10 [(1,p 0x19312814939144d1483122082),(2,p 0x34b10840a1082),(1,p 0x6962108)] ?_
  decide +kernel

theorem step85974 : Forces 13 101 10 [1,0,6,0,0,0,4,0,9,3,5,2] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step41604 : Forces 13 101 9 [1,0,6,0,0,0,4,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step85968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85969⟩, True.intro⟩, step85970⟩, step85971⟩, step85972⟩, True.intro⟩, step85973⟩, step85974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18875 : Forces 13 101 8 [1,0,6,0,0,0,4,0,0,3,5,2] [] Required := by
  refine advance 9 11 ?_ step41604
  decide +kernel

theorem step8702 : Forces 13 101 7 [1,0,6,0,0,0,4,0,0,3,5,2] [] Required := by
  refine advance 10 12 ?_ step18875
  decide +kernel

theorem step8703 : Forces 13 101 7 [1,0,0,6,0,0,4,0,0,3,5,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step85975 : Forces 13 101 10 [1,0,0,0,6,0,4,0,0,3,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step85976 : Forces 13 101 10 [1,9,0,0,6,0,4,0,0,3,5,2] [] Required := by
  refine collision 0 2 9 12 10 ?_
  decide +kernel

theorem step225349 : Forces 13 101 12 [1,0,9,0,6,0,4,0,0,3,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step225350 : Forces 13 101 12 [1,11,9,0,6,0,4,0,0,3,5,2] [] Required := by
  refine priced 5 [(1,p 0x32990838f1cc5162906),(1,p 0x1084063182108),(1,p 0x4210)] ?_
  decide +kernel

theorem step225351 : Forces 13 101 12 [1,0,9,11,6,0,4,0,0,3,5,2] [] Required := by
  refine priced 10002 [(625,p 0xcb2620e448314398818c3162882),(313,p 0x32890838f1cc50e1882),(625,p 0x2a890838f1cc50e1882),(625,p 0x421018c60a1082)] ?_
  decide +kernel

theorem step225352 : Forces 13 101 12 [1,0,9,0,6,11,4,0,0,3,5,2] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e25061082911c83162882),(357,p 0x655250710830b10830e1882),(1429,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step318520 : Forces 13 101 13 [1,0,9,0,6,0,4,11,0,3,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step424294 : Forces 13 101 15 [1,12,9,0,6,0,4,11,0,3,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step424295 : Forces 13 101 15 [1,12,9,14,6,0,4,11,0,3,5,2] [] Required := by
  refine priced 9997 [(833,p 0xc98940c49c89062873103186),(2500,p 0x318c)] ?_
  decide +kernel

theorem step424296 : Forces 13 101 15 [1,12,9,0,6,14,4,11,0,3,5,2] [] Required := by
  refine priced 3 [(1,p 0x2d29162106)] ?_
  decide +kernel

theorem step424297 : Forces 13 101 15 [1,12,9,0,6,0,4,11,14,3,5,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step387501 : Forces 13 101 14 [1,12,9,0,6,0,4,11,0,3,5,2] [] Required := by
  refine splitGap ?_ step424294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424295⟩, True.intro⟩, step424296⟩, True.intro⟩, True.intro⟩, step424297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318521 : Forces 13 101 13 [1,12,9,0,6,0,4,11,0,3,5,2] [] Required := by
  refine advance 0 2 ?_ step387501
  decide +kernel

theorem step318522 : Forces 13 101 13 [1,0,9,12,6,0,4,11,0,3,5,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831439881cc3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step318523 : Forces 13 101 13 [1,0,9,0,6,12,4,11,0,3,5,2] [] Required := by
  refine priced 10006 [(220,p 0x32625031271493111c83162882),(55,p 0x326250312714930f1483122082),(220,p 0x326250312712930f1483122082),(1648,p 0x14948b10830e1882)] ?_
  decide +kernel

theorem step318524 : Forces 13 101 13 [1,0,9,0,6,0,4,11,12,3,5,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step225353 : Forces 13 101 12 [1,0,9,0,6,0,4,11,0,3,5,2] [] Required := by
  refine splitGap ?_ step318520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318521⟩, True.intro⟩, step318522⟩, True.intro⟩, step318523⟩, True.intro⟩, True.intro⟩, step318524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225354 : Forces 13 101 12 [1,0,9,0,6,0,4,0,11,3,5,2] [] Required := by
  refine priced 8 [(1,p 0x54841c78e628d14830e1882),(1,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step147232 : Forces 13 101 11 [1,0,9,0,6,0,4,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step225349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225350⟩, True.intro⟩, step225351⟩, True.intro⟩, step225352⟩, True.intro⟩, step225353⟩, step225354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85977 : Forces 13 101 10 [1,0,9,0,6,0,4,0,0,3,5,2] [] Required := by
  refine advance 9 12 ?_ step147232
  decide +kernel

theorem step85978 : Forces 13 101 10 [1,0,0,9,6,0,4,0,0,3,5,2] [] Required := by
  refine priced 9998 [(517,p 0x1964c41c89062873106962882),(345,p 0xca2420e3c731458e1882),(862,p 0xaa2420e3c631448a1082),(690,p 0x990840631838a1082),(689,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step85979 : Forces 13 101 10 [1,0,0,0,6,9,4,0,0,3,5,2] [] Required := by
  refine priced 10002 [(455,p 0x1964a41c420c21051e58e1882),(454,p 0x65321071638e1882),(3182,p 0x1321081638a1082)] ?_
  decide +kernel

theorem step85980 : Forces 13 101 10 [1,0,0,0,6,0,4,9,0,3,5,2] [] Required := by
  refine priced 9998 [(833,p 0x19312818939120c51e6962882),(834,p 0xd18c51238a1082),(833,p 0x631838a1082)] ?_
  decide +kernel

theorem step85981 : Forces 13 101 10 [1,0,0,0,6,0,4,0,9,3,5,2] [] Required := by
  refine priced 10000 [(357,p 0xc98839320c51e7962882),(238,p 0x990838f1cc51e58e1882),(1548,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step41605 : Forces 13 101 9 [1,0,0,0,6,0,4,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step85975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85976⟩, step85977⟩, step85978⟩, True.intro⟩, step85979⟩, True.intro⟩, step85980⟩, step85981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18876 : Forces 13 101 8 [1,0,0,0,6,0,4,0,0,3,5,2] [] Required := by
  refine advance 9 11 ?_ step41605
  decide +kernel

theorem step8704 : Forces 13 101 7 [1,0,0,0,6,0,4,0,0,3,5,2] [] Required := by
  refine advance 10 12 ?_ step18876
  decide +kernel

theorem step8705 : Forces 13 101 7 [1,0,0,0,0,6,4,0,0,3,5,2] [] Required := by
  refine collision 5 7 9 12 10 ?_
  decide +kernel

theorem step8706 : Forces 13 101 7 [1,0,0,0,0,0,4,6,0,3,5,2] [] Required := by
  refine collision 6 8 9 12 10 ?_
  decide +kernel

theorem step8707 : Forces 13 101 7 [1,0,0,0,0,0,4,0,6,3,5,2] [] Required := by
  refine priced 10002 [(455,p 0x192d072279e5922082),(454,p 0x1325071e79658e1882),(909,p 0x1321071e69648e1882),(909,p 0x21081e59638a1082)] ?_
  decide +kernel

theorem step3289 : Forces 13 101 6 [1,0,0,0,0,0,4,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step8700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8701⟩, step8702⟩, step8703⟩, step8704⟩, step8705⟩, True.intro⟩, step8706⟩, step8707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3290 : Forces 13 101 6 [1,0,0,0,0,0,0,4,0,3,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a689e5962882),(1,p 0x3262d46494a09a279a4922082),(1,p 0x3262d44c94a089e69638e1882)] ?_
  decide +kernel

theorem step18877 : Forces 13 101 8 [1,5,0,0,0,0,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step41606 : Forces 13 101 9 [1,5,7,0,0,0,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step41607 : Forces 13 101 9 [1,5,7,8,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94941344d18a40a51852882942),(257,p 0xc98b51529282689a2948),(769,p 0xc98b51529282289a2948),(513,p 0xc98b51325282279a2948),(256,p 0x1e318c)] ?_
  decide +kernel

theorem step85982 : Forces 13 101 10 [1,5,7,0,8,0,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85983 : Forces 13 101 10 [1,5,7,9,8,0,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0baa498a20c41061863083182),(104,p 0x3262d464c4a0baa498a1cc40e61863083182),(48,p 0x3262d464c4a0baa418a1cc40e61863083182),(19,p 0xc98b51931282e89062873103986),(200,p 0xc98b51931282e89062863103186),(200,p 0xc98b51931282a89062863103186),(19,p 0xc98b5192d282a89062863103186),(19,p 0x64c5a8c9694114473143188),(57,p 0x3262d464b4a08a2398a),(38,p 0x3262d464a4a08a2398a),(19,p 0x3262d454a4a08a2318a),(915,p 0xc98b50a4a489e318a)] ?_
  decide +kernel

theorem step147233 : Forces 13 101 11 [1,5,7,0,8,9,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147234 : Forces 13 101 11 [1,5,7,10,8,9,0,4,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step225355 : Forces 13 101 12 [1,5,7,0,8,9,10,4,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step225356 : Forces 13 101 12 [1,5,7,11,8,9,10,4,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step225357 : Forces 13 101 12 [1,5,7,0,8,9,10,4,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step225358 : Forces 13 101 12 [1,5,7,0,8,9,10,4,0,3,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step147235 : Forces 13 101 11 [1,5,7,0,8,9,10,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step225355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225357⟩, True.intro⟩, step225358⟩, True.intro⟩
  decide +kernel

theorem step147236 : Forces 13 101 11 [1,5,7,0,8,9,0,4,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step147237 : Forces 13 101 11 [1,5,7,0,8,9,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85984 : Forces 13 101 10 [1,5,7,0,8,9,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147234⟩, True.intro⟩, True.intro⟩, step147235⟩, True.intro⟩, step147236⟩, True.intro⟩, step147237⟩, True.intro⟩
  decide +kernel

theorem step85985 : Forces 13 101 10 [1,5,7,0,8,0,9,4,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step85986 : Forces 13 101 10 [1,5,7,0,8,0,0,4,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85987 : Forces 13 101 10 [1,5,7,0,8,0,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41608 : Forces 13 101 9 [1,5,7,0,8,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step85982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85983⟩, True.intro⟩, step85984⟩, step85985⟩, True.intro⟩, step85986⟩, True.intro⟩, step85987⟩, True.intro⟩
  decide +kernel

theorem step85988 : Forces 13 101 10 [1,5,7,0,0,8,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85989 : Forces 13 101 10 [1,5,7,9,0,8,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step147238 : Forces 13 101 11 [1,5,7,0,9,8,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147239 : Forces 13 101 11 [1,5,7,10,9,8,0,4,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step147240 : Forces 13 101 11 [1,5,7,0,9,8,10,4,0,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94940949c68a41842082102),(6,p 0xc98b5152928162106),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step147241 : Forces 13 101 11 [1,5,7,0,9,8,0,4,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step147242 : Forces 13 101 11 [1,5,7,0,9,8,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85990 : Forces 13 101 10 [1,5,7,0,9,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147239⟩, True.intro⟩, True.intro⟩, step147240⟩, True.intro⟩, step147241⟩, True.intro⟩, step147242⟩, True.intro⟩
  decide +kernel

theorem step85991 : Forces 13 101 10 [1,5,7,0,0,8,9,4,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step85992 : Forces 13 101 10 [1,5,7,0,0,8,0,4,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85993 : Forces 13 101 10 [1,5,7,0,0,8,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41609 : Forces 13 101 9 [1,5,7,0,0,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step85988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85989⟩, step85990⟩, True.intro⟩, step85991⟩, True.intro⟩, step85992⟩, True.intro⟩, step85993⟩, True.intro⟩
  decide +kernel

theorem step41610 : Forces 13 101 9 [1,5,7,0,0,0,8,4,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step41611 : Forces 13 101 9 [1,5,7,0,0,0,0,4,8,3,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step41612 : Forces 13 101 9 [1,5,7,0,0,0,0,4,0,3,8,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step18878 : Forces 13 101 8 [1,5,7,0,0,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41607⟩, step41608⟩, step41609⟩, step41610⟩, True.intro⟩, step41611⟩, True.intro⟩, step41612⟩, True.intro⟩
  decide +kernel

theorem step41613 : Forces 13 101 9 [1,5,0,7,0,0,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step41614 : Forces 13 101 9 [1,5,8,7,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94941344d18a40a51852882942),(257,p 0xc98b51529282689a2948),(769,p 0xc98b51529282289a2948),(513,p 0xc98b51325282279a2948),(256,p 0x1e318c)] ?_
  decide +kernel

theorem step85994 : Forces 13 101 10 [1,5,0,7,8,0,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step85995 : Forces 13 101 10 [1,5,9,7,8,0,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step85996 : Forces 13 101 10 [1,5,0,7,8,9,0,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step85997 : Forces 13 101 10 [1,5,0,7,8,0,9,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step85998 : Forces 13 101 10 [1,5,0,7,8,0,0,4,9,3,0,2] [] Required := by
  refine priced 9998 [(1034,p 0x3262d4316918b41544831439882c518828c2),(173,p 0x19316a18b4913c6314318824318818c2),(172,p 0x64c5a879a318a)] ?_
  decide +kernel

theorem step147243 : Forces 13 101 11 [1,5,0,7,8,0,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step147244 : Forces 13 101 11 [1,5,10,7,8,0,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step387502 : Forces 13 101 14 [1,5,0,7,8,10,0,4,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387503 : Forces 13 101 14 [1,5,13,7,8,10,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step448279 : Forces 13 101 17 [1,5,0,7,8,10,13,4,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448280 : Forces 13 101 17 [1,5,16,7,8,10,13,4,0,3,9,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step448281 : Forces 13 101 17 [1,5,0,7,8,10,13,4,16,3,9,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step441347 : Forces 13 101 16 [1,5,0,7,8,10,13,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step448279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424298 : Forces 13 101 15 [1,5,0,7,8,10,13,4,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step441347
  decide +kernel

theorem step387504 : Forces 13 101 14 [1,5,0,7,8,10,13,4,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424298
  decide +kernel

theorem step387505 : Forces 13 101 14 [1,5,0,7,8,10,0,4,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318525 : Forces 13 101 13 [1,5,0,7,8,10,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step387502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387504⟩, True.intro⟩, step387505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225359 : Forces 13 101 12 [1,5,0,7,8,10,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318525
  decide +kernel

theorem step147245 : Forces 13 101 11 [1,5,0,7,8,10,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225359
  decide +kernel

theorem step147246 : Forces 13 101 11 [1,5,0,7,8,0,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147247 : Forces 13 101 11 [1,5,0,7,8,0,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step85999 : Forces 13 101 10 [1,5,0,7,8,0,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147244⟩, True.intro⟩, True.intro⟩, step147245⟩, step147246⟩, True.intro⟩, step147247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41615 : Forces 13 101 9 [1,5,0,7,8,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step85994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85995⟩, True.intro⟩, True.intro⟩, step85996⟩, step85997⟩, True.intro⟩, step85998⟩, True.intro⟩, step85999⟩, True.intro⟩
  decide +kernel

theorem step86000 : Forces 13 101 10 [1,5,0,7,0,8,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step86001 : Forces 13 101 10 [1,5,9,7,0,8,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step147248 : Forces 13 101 11 [1,5,0,7,9,8,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step147249 : Forces 13 101 11 [1,5,10,7,9,8,0,4,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step147250 : Forces 13 101 11 [1,5,0,7,9,8,10,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e34518828c2)] ?_
  decide +kernel

theorem step147251 : Forces 13 101 11 [1,5,0,7,9,8,0,4,10,3,0,2] [] Required := by
  refine collision 4 6 7 10 17 ?_
  decide +kernel

theorem step225360 : Forces 13 101 12 [1,5,0,7,9,8,0,4,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step225361 : Forces 13 101 12 [1,5,11,7,9,8,0,4,0,3,10,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step225362 : Forces 13 101 12 [1,5,0,7,9,8,11,4,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step225363 : Forces 13 101 12 [1,5,0,7,9,8,0,4,11,3,10,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step147252 : Forces 13 101 11 [1,5,0,7,9,8,0,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step225360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225362⟩, True.intro⟩, step225363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86002 : Forces 13 101 10 [1,5,0,7,9,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147250⟩, True.intro⟩, step147251⟩, True.intro⟩, step147252⟩, True.intro⟩
  decide +kernel

theorem step147253 : Forces 13 101 11 [1,5,0,7,0,8,9,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147254 : Forces 13 101 11 [1,5,10,7,0,8,9,4,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step147255 : Forces 13 101 11 [1,5,0,7,10,8,9,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step147256 : Forces 13 101 11 [1,5,0,7,0,8,9,4,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step147257 : Forces 13 101 11 [1,5,0,7,0,8,9,4,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86003 : Forces 13 101 10 [1,5,0,7,0,8,9,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147254⟩, True.intro⟩, step147255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147256⟩, True.intro⟩, step147257⟩, True.intro⟩
  decide +kernel

theorem step86004 : Forces 13 101 10 [1,5,0,7,0,8,0,4,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step147258 : Forces 13 101 11 [1,5,0,7,0,8,0,4,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step147259 : Forces 13 101 11 [1,5,10,7,0,8,0,4,0,3,9,2] [] Required := by
  refine priced 9999 [(294,p 0x64c4a0a90730d18a40a51852882942),(294,p 0xc98941120e61a2948),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step387506 : Forces 13 101 14 [1,5,0,7,10,8,0,4,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387507 : Forces 13 101 14 [1,5,13,7,10,8,0,4,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step387508 : Forces 13 101 14 [1,5,0,7,10,8,13,4,0,3,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step387509 : Forces 13 101 14 [1,5,0,7,10,8,0,4,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318526 : Forces 13 101 13 [1,5,0,7,10,8,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step387506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387508⟩, True.intro⟩, step387509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225364 : Forces 13 101 12 [1,5,0,7,10,8,0,4,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318526
  decide +kernel

theorem step147260 : Forces 13 101 11 [1,5,0,7,10,8,0,4,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225364
  decide +kernel

theorem step147261 : Forces 13 101 11 [1,5,0,7,0,8,10,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step147262 : Forces 13 101 11 [1,5,0,7,0,8,0,4,10,3,9,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step86005 : Forces 13 101 10 [1,5,0,7,0,8,0,4,0,3,9,2] [] Required := by
  refine splitGap ?_ step147258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147259⟩, True.intro⟩, step147260⟩, True.intro⟩, step147261⟩, True.intro⟩, step147262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41616 : Forces 13 101 9 [1,5,0,7,0,8,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86001⟩, True.intro⟩, step86002⟩, True.intro⟩, step86003⟩, True.intro⟩, step86004⟩, True.intro⟩, step86005⟩, True.intro⟩
  decide +kernel

theorem step86006 : Forces 13 101 10 [1,5,0,7,0,0,8,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step86007 : Forces 13 101 10 [1,5,9,7,0,0,8,4,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step147263 : Forces 13 101 11 [1,5,0,7,9,0,8,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step147264 : Forces 13 101 11 [1,5,10,7,9,0,8,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step147265 : Forces 13 101 11 [1,5,0,7,9,10,8,4,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e34518828c2)] ?_
  decide +kernel

theorem step147266 : Forces 13 101 11 [1,5,0,7,9,0,8,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147267 : Forces 13 101 11 [1,5,0,7,9,0,8,4,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step86008 : Forces 13 101 10 [1,5,0,7,9,0,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147264⟩, True.intro⟩, True.intro⟩, step147265⟩, True.intro⟩, True.intro⟩, step147266⟩, True.intro⟩, step147267⟩, True.intro⟩
  decide +kernel

theorem step147268 : Forces 13 101 11 [1,5,0,7,0,9,8,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step147269 : Forces 13 101 11 [1,5,10,7,0,9,8,4,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step147270 : Forces 13 101 11 [1,5,0,7,10,9,8,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step147271 : Forces 13 101 11 [1,5,0,7,0,9,8,4,10,3,0,2] [] Required := by
  refine collision 5 7 7 10 17 ?_
  decide +kernel

theorem step147272 : Forces 13 101 11 [1,5,0,7,0,9,8,4,0,3,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step86009 : Forces 13 101 10 [1,5,0,7,0,9,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147269⟩, True.intro⟩, step147270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147271⟩, True.intro⟩, step147272⟩, True.intro⟩
  decide +kernel

theorem step86010 : Forces 13 101 10 [1,5,0,7,0,0,8,4,9,3,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step86011 : Forces 13 101 10 [1,5,0,7,0,0,8,4,0,3,9,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step41617 : Forces 13 101 9 [1,5,0,7,0,0,8,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86007⟩, True.intro⟩, step86008⟩, step86009⟩, True.intro⟩, True.intro⟩, step86010⟩, True.intro⟩, step86011⟩, True.intro⟩
  decide +kernel

theorem step41618 : Forces 13 101 9 [1,5,0,7,0,0,0,4,8,3,0,2] [] Required := by
  refine priced 10000 [(111,p 0x64c5a862d2316832aa641482c518828c2),(556,p 0x64c5a862d23168269a239482c518828c2),(222,p 0x64c5a862d231682689e314824418820c2),(222,p 0x3262d431692689e314824418820c2),(222,p 0x3262d431692279a314824418820c2)] ?_
  decide +kernel

theorem step86012 : Forces 13 101 10 [1,5,0,7,0,0,0,4,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step86013 : Forces 13 101 10 [1,5,9,7,0,0,0,4,0,3,8,2] [] Required := by
  refine priced 10001 [(1111,p 0x3262504513452902946),(556,p 0x525244f3452902946),(555,p 0x89a294a),(2778,p 0x79a294a)] ?_
  decide +kernel

theorem step318527 : Forces 13 101 13 [1,5,0,7,9,0,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step318528 : Forces 13 101 13 [1,5,12,7,9,0,0,4,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xc9894134483143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step424299 : Forces 13 101 15 [1,5,0,7,9,12,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424300 : Forces 13 101 15 [1,5,14,7,9,12,0,4,0,3,8,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step441348 : Forces 13 101 16 [1,5,0,7,9,12,14,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441349 : Forces 13 101 16 [1,5,15,7,9,12,14,4,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step441350 : Forces 13 101 16 [1,5,0,7,9,12,14,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424301 : Forces 13 101 15 [1,5,0,7,9,12,14,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424302 : Forces 13 101 15 [1,5,0,7,9,12,0,4,14,3,8,2] [] Required := by
  refine collision 4 6 7 10 21 ?_
  decide +kernel

theorem step387510 : Forces 13 101 14 [1,5,0,7,9,12,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424301⟩, True.intro⟩, step424302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318529 : Forces 13 101 13 [1,5,0,7,9,12,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387510
  decide +kernel

theorem step318530 : Forces 13 101 13 [1,5,0,7,9,0,12,4,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step318531 : Forces 13 101 13 [1,5,0,7,9,0,0,4,12,3,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step225365 : Forces 13 101 12 [1,5,0,7,9,0,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318528⟩, True.intro⟩, True.intro⟩, step318529⟩, step318530⟩, True.intro⟩, step318531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147273 : Forces 13 101 11 [1,5,0,7,9,0,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225365
  decide +kernel

theorem step86014 : Forces 13 101 10 [1,5,0,7,9,0,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147273
  decide +kernel

theorem step318532 : Forces 13 101 13 [1,5,0,7,0,9,0,4,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318533 : Forces 13 101 13 [1,5,12,7,0,9,0,4,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step424303 : Forces 13 101 15 [1,5,0,7,12,9,0,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424304 : Forces 13 101 15 [1,5,14,7,12,9,0,4,0,3,8,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step441351 : Forces 13 101 16 [1,5,0,7,12,9,14,4,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441352 : Forces 13 101 16 [1,5,15,7,12,9,14,4,0,3,8,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step441353 : Forces 13 101 16 [1,5,0,7,12,9,14,4,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step424305 : Forces 13 101 15 [1,5,0,7,12,9,14,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step441351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424306 : Forces 13 101 15 [1,5,0,7,12,9,0,4,14,3,8,2] [] Required := by
  refine collision 4 6 7 10 21 ?_
  decide +kernel

theorem step387511 : Forces 13 101 14 [1,5,0,7,12,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424305⟩, True.intro⟩, step424306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318534 : Forces 13 101 13 [1,5,0,7,12,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387511
  decide +kernel

theorem step424307 : Forces 13 101 15 [1,5,0,7,0,9,12,4,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424308 : Forces 13 101 15 [1,5,14,7,0,9,12,4,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step424309 : Forces 13 101 15 [1,5,0,7,14,9,12,4,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step424310 : Forces 13 101 15 [1,5,0,7,0,9,12,4,14,3,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step387512 : Forces 13 101 14 [1,5,0,7,0,9,12,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step424307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424308⟩, True.intro⟩, step424309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318535 : Forces 13 101 13 [1,5,0,7,0,9,12,4,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387512
  decide +kernel

theorem step318536 : Forces 13 101 13 [1,5,0,7,0,9,0,4,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step225366 : Forces 13 101 12 [1,5,0,7,0,9,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step318532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318533⟩, True.intro⟩, step318534⟩, True.intro⟩, step318535⟩, True.intro⟩, step318536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147274 : Forces 13 101 11 [1,5,0,7,0,9,0,4,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225366
  decide +kernel

theorem step86015 : Forces 13 101 10 [1,5,0,7,0,9,0,4,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step147274
  decide +kernel

theorem step86016 : Forces 13 101 10 [1,5,0,7,0,0,9,4,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step86017 : Forces 13 101 10 [1,5,0,7,0,0,0,4,9,3,8,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step41619 : Forces 13 101 9 [1,5,0,7,0,0,0,4,0,3,8,2] [] Required := by
  refine splitGap ?_ step86012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86013⟩, True.intro⟩, step86014⟩, step86015⟩, step86016⟩, True.intro⟩, step86017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18879 : Forces 13 101 8 [1,5,0,7,0,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41614⟩, True.intro⟩, step41615⟩, step41616⟩, step41617⟩, True.intro⟩, step41618⟩, True.intro⟩, step41619⟩, True.intro⟩
  decide +kernel

end Pure13L101
