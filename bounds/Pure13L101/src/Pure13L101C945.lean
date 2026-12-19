import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33223 : Forces 13 101 9 [1,3,7,0,0,0,6,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step33224 : Forces 13 101 9 [1,3,7,8,0,0,6,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step71346 : Forces 13 101 10 [1,3,7,0,8,0,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step71347 : Forces 13 101 10 [1,3,7,9,8,0,6,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step295182 : Forces 13 101 13 [1,3,7,0,8,9,6,0,5,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step295183 : Forces 13 101 13 [1,3,7,12,8,9,6,0,5,0,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step295184 : Forces 13 101 13 [1,3,7,0,8,9,6,12,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295185 : Forces 13 101 13 [1,3,7,0,8,9,6,0,5,12,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step372872 : Forces 13 101 14 [1,3,7,0,8,9,6,0,5,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step372873 : Forces 13 101 14 [1,3,7,13,8,9,6,0,5,0,12,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step372874 : Forces 13 101 14 [1,3,7,0,8,9,6,13,5,0,12,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0x54a5242108)] ?_
  decide +kernel

theorem step372875 : Forces 13 101 14 [1,3,7,0,8,9,6,0,5,13,12,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step295186 : Forces 13 101 13 [1,3,7,0,8,9,6,0,5,0,12,2] [] Required := by
  refine splitGap ?_ step372872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372874⟩, True.intro⟩, step372875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204317 : Forces 13 101 12 [1,3,7,0,8,9,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step295182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295184⟩, True.intro⟩, step295185⟩, step295186⟩, True.intro⟩
  decide +kernel

theorem step129463 : Forces 13 101 11 [1,3,7,0,8,9,6,0,5,0,0,2] [] Required := by
  refine advance 0 3 ?_ step204317
  decide +kernel

theorem step71348 : Forces 13 101 10 [1,3,7,0,8,9,6,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step129463
  decide +kernel

theorem step71349 : Forces 13 101 10 [1,3,7,0,8,0,6,9,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step295187 : Forces 13 101 13 [1,3,7,0,8,0,6,0,5,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step295188 : Forces 13 101 13 [1,3,7,12,8,0,6,0,5,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b493250722398a),(1,p 0xc98b513250722398a)] ?_
  decide +kernel

theorem step372876 : Forces 13 101 14 [1,3,7,0,8,12,6,0,5,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step372877 : Forces 13 101 14 [1,3,7,13,8,12,6,0,5,9,0,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step372878 : Forces 13 101 14 [1,3,7,0,8,12,6,13,5,9,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step446137 : Forces 13 101 17 [1,3,7,0,8,12,6,0,5,9,13,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step446138 : Forces 13 101 17 [1,3,7,16,8,12,6,0,5,9,13,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step446139 : Forces 13 101 17 [1,3,7,0,8,12,6,16,5,9,13,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step437076 : Forces 13 101 16 [1,3,7,0,8,12,6,0,5,9,13,2] [] Required := by
  refine splitGap ?_ step446137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415995 : Forces 13 101 15 [1,3,7,0,8,12,6,0,5,9,13,2] [] Required := by
  refine advance 10 12 ?_ step437076
  decide +kernel

theorem step372879 : Forces 13 101 14 [1,3,7,0,8,12,6,0,5,9,13,2] [] Required := by
  refine advance 8 10 ?_ step415995
  decide +kernel

theorem step295189 : Forces 13 101 13 [1,3,7,0,8,12,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step372876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372878⟩, True.intro⟩, True.intro⟩, step372879⟩, True.intro⟩
  decide +kernel

theorem step295190 : Forces 13 101 13 [1,3,7,0,8,0,6,12,5,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step295191 : Forces 13 101 13 [1,3,7,0,8,0,6,0,5,9,12,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step204318 : Forces 13 101 12 [1,3,7,0,8,0,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step295187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295188⟩, True.intro⟩, step295189⟩, True.intro⟩, step295190⟩, True.intro⟩, True.intro⟩, step295191⟩, True.intro⟩
  decide +kernel

theorem step129464 : Forces 13 101 11 [1,3,7,0,8,0,6,0,5,9,0,2] [] Required := by
  refine advance 0 3 ?_ step204318
  decide +kernel

theorem step71350 : Forces 13 101 10 [1,3,7,0,8,0,6,0,5,9,0,2] [] Required := by
  refine advance 1 3 ?_ step129464
  decide +kernel

theorem step71351 : Forces 13 101 10 [1,3,7,0,8,0,6,0,5,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33225 : Forces 13 101 9 [1,3,7,0,8,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71347⟩, True.intro⟩, step71348⟩, True.intro⟩, step71349⟩, True.intro⟩, step71350⟩, step71351⟩, True.intro⟩
  decide +kernel

theorem step71352 : Forces 13 101 10 [1,3,7,0,0,8,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step71353 : Forces 13 101 10 [1,3,7,9,0,8,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98a495250712830f1ca40c51852882942),(967,p 0x6593149264a0e21061e3148),(968,p 0xcaa52924c841c314a),(161,p 0x62d6)] ?_
  decide +kernel

theorem step295192 : Forces 13 101 13 [1,3,7,0,9,8,6,0,5,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step295193 : Forces 13 101 13 [1,3,7,12,9,8,6,0,5,0,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step295194 : Forces 13 101 13 [1,3,7,0,9,8,6,12,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295195 : Forces 13 101 13 [1,3,7,0,9,8,6,0,5,12,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step295196 : Forces 13 101 13 [1,3,7,0,9,8,6,0,5,0,12,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step204319 : Forces 13 101 12 [1,3,7,0,9,8,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step295192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295194⟩, True.intro⟩, step295195⟩, step295196⟩, True.intro⟩
  decide +kernel

theorem step129465 : Forces 13 101 11 [1,3,7,0,9,8,6,0,5,0,0,2] [] Required := by
  refine advance 0 3 ?_ step204319
  decide +kernel

theorem step71354 : Forces 13 101 10 [1,3,7,0,9,8,6,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step129465
  decide +kernel

theorem step71355 : Forces 13 101 10 [1,3,7,0,0,8,6,9,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step71356 : Forces 13 101 10 [1,3,7,0,0,8,6,0,5,9,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step71357 : Forces 13 101 10 [1,3,7,0,0,8,6,0,5,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33226 : Forces 13 101 9 [1,3,7,0,0,8,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71353⟩, step71354⟩, True.intro⟩, True.intro⟩, step71355⟩, True.intro⟩, step71356⟩, step71357⟩, True.intro⟩
  decide +kernel

theorem step33227 : Forces 13 101 9 [1,3,7,0,0,0,6,8,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314914a40a51c99e58a41852082902),(1,p 0x64a52879a2108)] ?_
  decide +kernel

theorem step33228 : Forces 13 101 9 [1,3,7,0,0,0,6,0,5,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c89e68a41852082902),(833,p 0x64c5a862d254941c89e58841842082102),(417,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step33229 : Forces 13 101 9 [1,3,7,0,0,0,6,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14668 : Forces 13 101 8 [1,3,7,0,0,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33224⟩, step33225⟩, step33226⟩, True.intro⟩, step33227⟩, True.intro⟩, step33228⟩, step33229⟩, True.intro⟩
  decide +kernel

theorem step33230 : Forces 13 101 9 [1,3,0,7,0,0,6,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step33231 : Forces 13 101 9 [1,3,8,7,0,0,6,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step71358 : Forces 13 101 10 [1,3,0,7,8,0,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71359 : Forces 13 101 10 [1,3,9,7,8,0,6,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step71360 : Forces 13 101 10 [1,3,0,7,8,9,6,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step71361 : Forces 13 101 10 [1,3,0,7,8,0,6,9,5,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step129466 : Forces 13 101 11 [1,3,0,7,8,0,6,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129467 : Forces 13 101 11 [1,3,10,7,8,0,6,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step204320 : Forces 13 101 12 [1,3,0,7,8,10,6,0,5,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204321 : Forces 13 101 12 [1,3,11,7,8,10,6,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step204322 : Forces 13 101 12 [1,3,0,7,8,10,6,11,5,9,0,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step204323 : Forces 13 101 12 [1,3,0,7,8,10,6,0,5,9,11,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step129468 : Forces 13 101 11 [1,3,0,7,8,10,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step204320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204322⟩, True.intro⟩, True.intro⟩, step204323⟩, True.intro⟩
  decide +kernel

theorem step129469 : Forces 13 101 11 [1,3,0,7,8,0,6,10,5,9,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step204324 : Forces 13 101 12 [1,3,0,7,8,0,6,0,5,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204325 : Forces 13 101 12 [1,3,11,7,8,0,6,0,5,9,10,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step204326 : Forces 13 101 12 [1,3,0,7,8,11,6,0,5,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step204327 : Forces 13 101 12 [1,3,0,7,8,0,6,11,5,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129470 : Forces 13 101 11 [1,3,0,7,8,0,6,0,5,9,10,2] [] Required := by
  refine splitGap ?_ step204324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204325⟩, True.intro⟩, True.intro⟩, step204326⟩, True.intro⟩, step204327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71362 : Forces 13 101 10 [1,3,0,7,8,0,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step129466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129467⟩, True.intro⟩, True.intro⟩, step129468⟩, True.intro⟩, step129469⟩, True.intro⟩, True.intro⟩, step129470⟩, True.intro⟩
  decide +kernel

theorem step129471 : Forces 13 101 11 [1,3,0,7,8,0,6,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129472 : Forces 13 101 11 [1,3,10,7,8,0,6,0,5,0,9,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a493250722398a),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step295197 : Forces 13 101 13 [1,3,0,7,8,10,6,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295198 : Forces 13 101 13 [1,3,12,7,8,10,6,0,5,0,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step295199 : Forces 13 101 13 [1,3,0,7,8,10,6,12,5,0,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step372880 : Forces 13 101 14 [1,3,0,7,8,10,6,0,5,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step372881 : Forces 13 101 14 [1,3,13,7,8,10,6,0,5,12,9,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step372882 : Forces 13 101 14 [1,3,0,7,8,10,6,13,5,12,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step295200 : Forces 13 101 13 [1,3,0,7,8,10,6,0,5,12,9,2] [] Required := by
  refine splitGap ?_ step372880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204328 : Forces 13 101 12 [1,3,0,7,8,10,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step295197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295199⟩, True.intro⟩, step295200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129473 : Forces 13 101 11 [1,3,0,7,8,10,6,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204328
  decide +kernel

theorem step129474 : Forces 13 101 11 [1,3,0,7,8,0,6,10,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129475 : Forces 13 101 11 [1,3,0,7,8,0,6,0,5,10,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step71363 : Forces 13 101 10 [1,3,0,7,8,0,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129472⟩, True.intro⟩, True.intro⟩, step129473⟩, True.intro⟩, step129474⟩, True.intro⟩, step129475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33232 : Forces 13 101 9 [1,3,0,7,8,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71359⟩, True.intro⟩, True.intro⟩, step71360⟩, True.intro⟩, step71361⟩, True.intro⟩, step71362⟩, step71363⟩, True.intro⟩
  decide +kernel

theorem step71364 : Forces 13 101 10 [1,3,0,7,0,8,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step71365 : Forces 13 101 10 [1,3,9,7,0,8,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98a495250712830f1ca40c51852882942),(967,p 0x6593149264a0e21061e3148),(968,p 0xcaa52924c841c314a),(161,p 0x62d6)] ?_
  decide +kernel

theorem step129476 : Forces 13 101 11 [1,3,0,7,9,8,6,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129477 : Forces 13 101 11 [1,3,10,7,9,8,6,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step129478 : Forces 13 101 11 [1,3,0,7,9,8,6,10,5,0,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step204329 : Forces 13 101 12 [1,3,0,7,9,8,6,0,5,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204330 : Forces 13 101 12 [1,3,11,7,9,8,6,0,5,10,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step204331 : Forces 13 101 12 [1,3,0,7,9,8,6,11,5,10,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204332 : Forces 13 101 12 [1,3,0,7,9,8,6,0,5,10,11,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step129479 : Forces 13 101 11 [1,3,0,7,9,8,6,0,5,10,0,2] [] Required := by
  refine splitGap ?_ step204329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204331⟩, True.intro⟩, True.intro⟩, step204332⟩, True.intro⟩
  decide +kernel

theorem step204333 : Forces 13 101 12 [1,3,0,7,9,8,6,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step204334 : Forces 13 101 12 [1,3,11,7,9,8,6,0,5,0,10,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step204335 : Forces 13 101 12 [1,3,0,7,9,8,6,11,5,0,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204336 : Forces 13 101 12 [1,3,0,7,9,8,6,0,5,11,10,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step129480 : Forces 13 101 11 [1,3,0,7,9,8,6,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step204333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204335⟩, True.intro⟩, step204336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71366 : Forces 13 101 10 [1,3,0,7,9,8,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129478⟩, True.intro⟩, step129479⟩, step129480⟩, True.intro⟩
  decide +kernel

theorem step71367 : Forces 13 101 10 [1,3,0,7,0,8,6,9,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step71368 : Forces 13 101 10 [1,3,0,7,0,8,6,0,5,9,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step129481 : Forces 13 101 11 [1,3,0,7,0,8,6,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step129482 : Forces 13 101 11 [1,3,10,7,0,8,6,0,5,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step295201 : Forces 13 101 13 [1,3,0,7,10,8,6,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295202 : Forces 13 101 13 [1,3,12,7,10,8,6,0,5,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step295203 : Forces 13 101 13 [1,3,0,7,10,8,6,12,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step295204 : Forces 13 101 13 [1,3,0,7,10,8,6,0,5,12,9,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step204337 : Forces 13 101 12 [1,3,0,7,10,8,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step295201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295203⟩, True.intro⟩, step295204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129483 : Forces 13 101 11 [1,3,0,7,10,8,6,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204337
  decide +kernel

theorem step295205 : Forces 13 101 13 [1,3,0,7,0,8,6,10,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295206 : Forces 13 101 13 [1,3,12,7,0,8,6,10,5,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295207 : Forces 13 101 13 [1,3,0,7,12,8,6,10,5,0,9,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step295208 : Forces 13 101 13 [1,3,0,7,0,8,6,10,5,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step204338 : Forces 13 101 12 [1,3,0,7,0,8,6,10,5,0,9,2] [] Required := by
  refine splitGap ?_ step295205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295206⟩, True.intro⟩, step295207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129484 : Forces 13 101 11 [1,3,0,7,0,8,6,10,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204338
  decide +kernel

theorem step295209 : Forces 13 101 13 [1,3,0,7,0,8,6,0,5,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295210 : Forces 13 101 13 [1,3,12,7,0,8,6,0,5,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step295211 : Forces 13 101 13 [1,3,0,7,12,8,6,0,5,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step295212 : Forces 13 101 13 [1,3,0,7,0,8,6,12,5,10,9,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step204339 : Forces 13 101 12 [1,3,0,7,0,8,6,0,5,10,9,2] [] Required := by
  refine splitGap ?_ step295209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295210⟩, True.intro⟩, step295211⟩, True.intro⟩, True.intro⟩, step295212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129485 : Forces 13 101 11 [1,3,0,7,0,8,6,0,5,10,9,2] [] Required := by
  refine advance 10 12 ?_ step204339
  decide +kernel

theorem step71369 : Forces 13 101 10 [1,3,0,7,0,8,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129482⟩, True.intro⟩, step129483⟩, True.intro⟩, True.intro⟩, step129484⟩, True.intro⟩, step129485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33233 : Forces 13 101 9 [1,3,0,7,0,8,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71365⟩, True.intro⟩, step71366⟩, True.intro⟩, True.intro⟩, step71367⟩, True.intro⟩, step71368⟩, step71369⟩, True.intro⟩
  decide +kernel

theorem step71370 : Forces 13 101 10 [1,3,0,7,0,0,6,8,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step71371 : Forces 13 101 10 [1,3,9,7,0,0,6,8,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step71372 : Forces 13 101 10 [1,3,0,7,9,0,6,8,5,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step71373 : Forces 13 101 10 [1,3,0,7,0,9,6,8,5,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71374 : Forces 13 101 10 [1,3,0,7,0,0,6,8,5,9,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step129486 : Forces 13 101 11 [1,3,0,7,0,0,6,8,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step129487 : Forces 13 101 11 [1,3,10,7,0,0,6,8,5,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step129488 : Forces 13 101 11 [1,3,0,7,10,0,6,8,5,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step295213 : Forces 13 101 13 [1,3,0,7,0,10,6,8,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295214 : Forces 13 101 13 [1,3,12,7,0,10,6,8,5,0,9,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step295215 : Forces 13 101 13 [1,3,0,7,12,10,6,8,5,0,9,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step295216 : Forces 13 101 13 [1,3,0,7,0,10,6,8,5,12,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step204340 : Forces 13 101 12 [1,3,0,7,0,10,6,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step295213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295214⟩, True.intro⟩, step295215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129489 : Forces 13 101 11 [1,3,0,7,0,10,6,8,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204340
  decide +kernel

theorem step129490 : Forces 13 101 11 [1,3,0,7,0,0,6,8,5,10,9,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step71375 : Forces 13 101 10 [1,3,0,7,0,0,6,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step129486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129487⟩, True.intro⟩, step129488⟩, step129489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33234 : Forces 13 101 9 [1,3,0,7,0,0,6,8,5,0,0,2] [] Required := by
  refine splitGap ?_ step71370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71371⟩, True.intro⟩, step71372⟩, step71373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71374⟩, step71375⟩, True.intro⟩
  decide +kernel

theorem step71376 : Forces 13 101 10 [1,3,0,7,0,0,6,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71377 : Forces 13 101 10 [1,3,9,7,0,0,6,0,5,8,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step129491 : Forces 13 101 11 [1,3,0,7,9,0,6,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129492 : Forces 13 101 11 [1,3,10,7,9,0,6,0,5,8,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step129493 : Forces 13 101 11 [1,3,0,7,9,10,6,0,5,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step129494 : Forces 13 101 11 [1,3,0,7,9,0,6,10,5,8,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step204341 : Forces 13 101 12 [1,3,0,7,9,0,6,0,5,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204342 : Forces 13 101 12 [1,3,11,7,9,0,6,0,5,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step204343 : Forces 13 101 12 [1,3,0,7,9,11,6,0,5,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204344 : Forces 13 101 12 [1,3,0,7,9,0,6,11,5,8,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step129495 : Forces 13 101 11 [1,3,0,7,9,0,6,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step204341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204342⟩, True.intro⟩, True.intro⟩, step204343⟩, True.intro⟩, step204344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71378 : Forces 13 101 10 [1,3,0,7,9,0,6,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step129491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129492⟩, True.intro⟩, True.intro⟩, step129493⟩, True.intro⟩, step129494⟩, True.intro⟩, True.intro⟩, step129495⟩, True.intro⟩
  decide +kernel

theorem step71379 : Forces 13 101 10 [1,3,0,7,0,9,6,0,5,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71380 : Forces 13 101 10 [1,3,0,7,0,0,6,9,5,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step129496 : Forces 13 101 11 [1,3,0,7,0,0,6,0,5,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step129497 : Forces 13 101 11 [1,3,10,7,0,0,6,0,5,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step129498 : Forces 13 101 11 [1,3,0,7,10,0,6,0,5,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step295217 : Forces 13 101 13 [1,3,0,7,0,10,6,0,5,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295218 : Forces 13 101 13 [1,3,12,7,0,10,6,0,5,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step295219 : Forces 13 101 13 [1,3,0,7,12,10,6,0,5,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step295220 : Forces 13 101 13 [1,3,0,7,0,10,6,12,5,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step204345 : Forces 13 101 12 [1,3,0,7,0,10,6,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step295217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295218⟩, True.intro⟩, step295219⟩, True.intro⟩, True.intro⟩, step295220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129499 : Forces 13 101 11 [1,3,0,7,0,10,6,0,5,8,9,2] [] Required := by
  refine advance 10 12 ?_ step204345
  decide +kernel

theorem step129500 : Forces 13 101 11 [1,3,0,7,0,0,6,10,5,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step71381 : Forces 13 101 10 [1,3,0,7,0,0,6,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step129496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129497⟩, True.intro⟩, step129498⟩, step129499⟩, True.intro⟩, step129500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33235 : Forces 13 101 9 [1,3,0,7,0,0,6,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step71376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71377⟩, True.intro⟩, step71378⟩, step71379⟩, True.intro⟩, step71380⟩, True.intro⟩, True.intro⟩, step71381⟩, True.intro⟩
  decide +kernel

theorem step71382 : Forces 13 101 10 [1,3,0,7,0,0,6,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71383 : Forces 13 101 10 [1,3,9,7,0,0,6,0,5,0,8,2] [] Required := by
  refine priced 10001 [(541,p 0x193149264a0e44f18a40a51852882942),(1621,p 0x3252924c941c79a2948),(270,p 0x52944c841c79a2948)] ?_
  decide +kernel

theorem step204346 : Forces 13 101 12 [1,3,0,7,9,0,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204347 : Forces 13 101 12 [1,3,11,7,9,0,6,0,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step295221 : Forces 13 101 13 [1,3,0,7,9,11,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295222 : Forces 13 101 13 [1,3,12,7,9,11,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step295223 : Forces 13 101 13 [1,3,0,7,9,11,6,12,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295224 : Forces 13 101 13 [1,3,0,7,9,11,6,0,5,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step204348 : Forces 13 101 12 [1,3,0,7,9,11,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295223⟩, True.intro⟩, step295224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204349 : Forces 13 101 12 [1,3,0,7,9,0,6,11,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204350 : Forces 13 101 12 [1,3,0,7,9,0,6,0,5,11,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129501 : Forces 13 101 11 [1,3,0,7,9,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204347⟩, True.intro⟩, True.intro⟩, step204348⟩, True.intro⟩, step204349⟩, True.intro⟩, step204350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71384 : Forces 13 101 10 [1,3,0,7,9,0,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129501
  decide +kernel

theorem step204351 : Forces 13 101 12 [1,3,0,7,0,9,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step204352 : Forces 13 101 12 [1,3,11,7,0,9,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step295225 : Forces 13 101 13 [1,3,0,7,11,9,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295226 : Forces 13 101 13 [1,3,12,7,11,9,6,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step295227 : Forces 13 101 13 [1,3,0,7,11,9,6,12,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step295228 : Forces 13 101 13 [1,3,0,7,11,9,6,0,5,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step204353 : Forces 13 101 12 [1,3,0,7,11,9,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295227⟩, True.intro⟩, step295228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295229 : Forces 13 101 13 [1,3,0,7,0,9,6,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295230 : Forces 13 101 13 [1,3,12,7,0,9,6,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step372883 : Forces 13 101 14 [1,3,0,7,12,9,6,11,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372884 : Forces 13 101 14 [1,3,13,7,12,9,6,11,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372885 : Forces 13 101 14 [1,3,0,7,12,9,6,11,5,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step295231 : Forces 13 101 13 [1,3,0,7,12,9,6,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step372883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295232 : Forces 13 101 13 [1,3,0,7,0,9,6,11,5,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step204354 : Forces 13 101 12 [1,3,0,7,0,9,6,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step295229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295230⟩, True.intro⟩, step295231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295233 : Forces 13 101 13 [1,3,0,7,0,9,6,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295234 : Forces 13 101 13 [1,3,12,7,0,9,6,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step295235 : Forces 13 101 13 [1,3,0,7,12,9,6,0,5,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step295236 : Forces 13 101 13 [1,3,0,7,0,9,6,12,5,11,8,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step204355 : Forces 13 101 12 [1,3,0,7,0,9,6,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step295233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295234⟩, True.intro⟩, step295235⟩, True.intro⟩, True.intro⟩, step295236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129502 : Forces 13 101 11 [1,3,0,7,0,9,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204352⟩, True.intro⟩, step204353⟩, True.intro⟩, True.intro⟩, step204354⟩, True.intro⟩, step204355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71385 : Forces 13 101 10 [1,3,0,7,0,9,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129502
  decide +kernel

theorem step204356 : Forces 13 101 12 [1,3,0,7,0,0,6,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step204357 : Forces 13 101 12 [1,3,11,7,0,0,6,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295237 : Forces 13 101 13 [1,3,0,7,11,0,6,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295238 : Forces 13 101 13 [1,3,12,7,11,0,6,9,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step295239 : Forces 13 101 13 [1,3,0,7,11,12,6,9,5,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step295240 : Forces 13 101 13 [1,3,0,7,11,0,6,9,5,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step204358 : Forces 13 101 12 [1,3,0,7,11,0,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step295237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295238⟩, True.intro⟩, True.intro⟩, step295239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295241 : Forces 13 101 13 [1,3,0,7,0,11,6,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295242 : Forces 13 101 13 [1,3,12,7,0,11,6,9,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372886 : Forces 13 101 14 [1,3,0,7,12,11,6,9,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372887 : Forces 13 101 14 [1,3,13,7,12,11,6,9,5,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step372888 : Forces 13 101 14 [1,3,0,7,12,11,6,9,5,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step295243 : Forces 13 101 13 [1,3,0,7,12,11,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step372886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295244 : Forces 13 101 13 [1,3,0,7,0,11,6,9,5,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step204359 : Forces 13 101 12 [1,3,0,7,0,11,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step295241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295242⟩, True.intro⟩, step295243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204360 : Forces 13 101 12 [1,3,0,7,0,0,6,9,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step129503 : Forces 13 101 11 [1,3,0,7,0,0,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step204356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204357⟩, True.intro⟩, step204358⟩, step204359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71386 : Forces 13 101 10 [1,3,0,7,0,0,6,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129503
  decide +kernel

theorem step204361 : Forces 13 101 12 [1,3,0,7,0,0,6,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step204362 : Forces 13 101 12 [1,3,11,7,0,0,6,0,5,9,8,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step295245 : Forces 13 101 13 [1,3,0,7,11,0,6,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step295246 : Forces 13 101 13 [1,3,12,7,11,0,6,0,5,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step295247 : Forces 13 101 13 [1,3,0,7,11,12,6,0,5,9,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step295248 : Forces 13 101 13 [1,3,0,7,11,0,6,12,5,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step204363 : Forces 13 101 12 [1,3,0,7,11,0,6,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step295245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295246⟩, True.intro⟩, True.intro⟩, step295247⟩, True.intro⟩, step295248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204364 : Forces 13 101 12 [1,3,0,7,0,11,6,0,5,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step204365 : Forces 13 101 12 [1,3,0,7,0,0,6,11,5,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129504 : Forces 13 101 11 [1,3,0,7,0,0,6,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step204361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204362⟩, True.intro⟩, step204363⟩, step204364⟩, True.intro⟩, step204365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71387 : Forces 13 101 10 [1,3,0,7,0,0,6,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step129504
  decide +kernel

theorem step33236 : Forces 13 101 9 [1,3,0,7,0,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71383⟩, True.intro⟩, step71384⟩, step71385⟩, True.intro⟩, step71386⟩, True.intro⟩, step71387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14669 : Forces 13 101 8 [1,3,0,7,0,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33231⟩, True.intro⟩, step33232⟩, step33233⟩, True.intro⟩, step33234⟩, True.intro⟩, step33235⟩, step33236⟩, True.intro⟩
  decide +kernel

end Pure13L101
