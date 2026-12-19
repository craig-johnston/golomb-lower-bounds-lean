import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33431 : Forces 13 101 9 [1,3,0,0,6,0,7,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71834 : Forces 13 101 10 [1,3,8,0,6,0,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step71835 : Forces 13 101 10 [1,3,8,9,6,0,7,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step130293 : Forces 13 101 11 [1,3,8,0,6,9,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step130294 : Forces 13 101 11 [1,3,8,10,6,9,7,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step373705 : Forces 13 101 14 [1,3,8,0,6,9,7,10,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373706 : Forces 13 101 14 [1,3,8,13,6,9,7,10,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c),(1,p 0x3262d46494a04a4e),(1,p 0x19316a264a50)] ?_
  decide +kernel

theorem step416409 : Forces 13 101 15 [1,3,8,0,6,9,7,10,13,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416410 : Forces 13 101 15 [1,3,8,14,6,9,7,10,13,5,0,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step416411 : Forces 13 101 15 [1,3,8,0,6,9,7,10,13,5,14,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step373707 : Forces 13 101 14 [1,3,8,0,6,9,7,10,13,5,0,2] [] Required := by
  refine splitGap ?_ step416409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416411⟩, True.intro⟩
  decide +kernel

theorem step373708 : Forces 13 101 14 [1,3,8,0,6,9,7,10,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296464 : Forces 13 101 13 [1,3,8,0,6,9,7,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step373705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373707⟩, True.intro⟩, step373708⟩, True.intro⟩
  decide +kernel

theorem step205378 : Forces 13 101 12 [1,3,8,0,6,9,7,10,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296464
  decide +kernel

theorem step130295 : Forces 13 101 11 [1,3,8,0,6,9,7,10,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205378
  decide +kernel

theorem step130296 : Forces 13 101 11 [1,3,8,0,6,9,7,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130297 : Forces 13 101 11 [1,3,8,0,6,9,7,0,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71836 : Forces 13 101 10 [1,3,8,0,6,9,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130295⟩, step130296⟩, True.intro⟩, step130297⟩, True.intro⟩
  decide +kernel

theorem step130298 : Forces 13 101 11 [1,3,8,0,6,0,7,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step130299 : Forces 13 101 11 [1,3,8,10,6,0,7,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step130300 : Forces 13 101 11 [1,3,8,0,6,10,7,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130301 : Forces 13 101 11 [1,3,8,0,6,0,7,9,10,5,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step130302 : Forces 13 101 11 [1,3,8,0,6,0,7,9,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71837 : Forces 13 101 10 [1,3,8,0,6,0,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130299⟩, True.intro⟩, step130300⟩, True.intro⟩, True.intro⟩, step130301⟩, True.intro⟩, step130302⟩, True.intro⟩
  decide +kernel

theorem step130303 : Forces 13 101 11 [1,3,8,0,6,0,7,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step130304 : Forces 13 101 11 [1,3,8,10,6,0,7,0,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step373709 : Forces 13 101 14 [1,3,8,0,6,10,7,0,9,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373710 : Forces 13 101 14 [1,3,8,13,6,10,7,0,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step437339 : Forces 13 101 16 [1,3,8,0,6,10,7,13,9,5,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step437340 : Forces 13 101 16 [1,3,8,15,6,10,7,13,9,5,0,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step437341 : Forces 13 101 16 [1,3,8,0,6,10,7,13,9,5,15,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step416412 : Forces 13 101 15 [1,3,8,0,6,10,7,13,9,5,0,2] [] Required := by
  refine splitGap ?_ step437339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437341⟩, True.intro⟩
  decide +kernel

theorem step373711 : Forces 13 101 14 [1,3,8,0,6,10,7,13,9,5,0,2] [] Required := by
  refine advance 8 10 ?_ step416412
  decide +kernel

theorem step373712 : Forces 13 101 14 [1,3,8,0,6,10,7,0,9,5,13,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step296465 : Forces 13 101 13 [1,3,8,0,6,10,7,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step373709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373711⟩, True.intro⟩, True.intro⟩, step373712⟩, True.intro⟩
  decide +kernel

theorem step205379 : Forces 13 101 12 [1,3,8,0,6,10,7,0,9,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296465
  decide +kernel

theorem step130305 : Forces 13 101 11 [1,3,8,0,6,10,7,0,9,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205379
  decide +kernel

theorem step130306 : Forces 13 101 11 [1,3,8,0,6,0,7,10,9,5,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step130307 : Forces 13 101 11 [1,3,8,0,6,0,7,0,9,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71838 : Forces 13 101 10 [1,3,8,0,6,0,7,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130304⟩, True.intro⟩, step130305⟩, True.intro⟩, step130306⟩, True.intro⟩, True.intro⟩, step130307⟩, True.intro⟩
  decide +kernel

theorem step71839 : Forces 13 101 10 [1,3,8,0,6,0,7,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33432 : Forces 13 101 9 [1,3,8,0,6,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71835⟩, True.intro⟩, step71836⟩, True.intro⟩, step71837⟩, step71838⟩, True.intro⟩, step71839⟩, True.intro⟩
  decide +kernel

theorem step71840 : Forces 13 101 10 [1,3,0,8,6,0,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71841 : Forces 13 101 10 [1,3,9,8,6,0,7,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step130308 : Forces 13 101 11 [1,3,0,8,6,9,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130309 : Forces 13 101 11 [1,3,10,8,6,9,7,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step205380 : Forces 13 101 12 [1,3,0,8,6,9,7,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205381 : Forces 13 101 12 [1,3,11,8,6,9,7,10,0,5,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step205382 : Forces 13 101 12 [1,3,0,8,6,9,7,10,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205383 : Forces 13 101 12 [1,3,0,8,6,9,7,10,0,5,11,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step130310 : Forces 13 101 11 [1,3,0,8,6,9,7,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205382⟩, True.intro⟩, step205383⟩, True.intro⟩
  decide +kernel

theorem step130311 : Forces 13 101 11 [1,3,0,8,6,9,7,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130312 : Forces 13 101 11 [1,3,0,8,6,9,7,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71842 : Forces 13 101 10 [1,3,0,8,6,9,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130310⟩, step130311⟩, True.intro⟩, step130312⟩, True.intro⟩
  decide +kernel

theorem step130313 : Forces 13 101 11 [1,3,0,8,6,0,7,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130314 : Forces 13 101 11 [1,3,10,8,6,0,7,9,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step130315 : Forces 13 101 11 [1,3,0,8,6,10,7,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130316 : Forces 13 101 11 [1,3,0,8,6,0,7,9,10,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step205384 : Forces 13 101 12 [1,3,0,8,6,0,7,9,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step205385 : Forces 13 101 12 [1,3,11,8,6,0,7,9,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step205386 : Forces 13 101 12 [1,3,0,8,6,11,7,9,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step205387 : Forces 13 101 12 [1,3,0,8,6,0,7,9,11,5,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130317 : Forces 13 101 11 [1,3,0,8,6,0,7,9,0,5,10,2] [] Required := by
  refine splitGap ?_ step205384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205385⟩, True.intro⟩, True.intro⟩, step205386⟩, True.intro⟩, True.intro⟩, step205387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71843 : Forces 13 101 10 [1,3,0,8,6,0,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130314⟩, True.intro⟩, True.intro⟩, step130315⟩, True.intro⟩, True.intro⟩, step130316⟩, True.intro⟩, step130317⟩, True.intro⟩
  decide +kernel

theorem step71844 : Forces 13 101 10 [1,3,0,8,6,0,7,0,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step71845 : Forces 13 101 10 [1,3,0,8,6,0,7,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step33433 : Forces 13 101 9 [1,3,0,8,6,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71841⟩, True.intro⟩, True.intro⟩, step71842⟩, True.intro⟩, step71843⟩, step71844⟩, True.intro⟩, step71845⟩, True.intro⟩
  decide +kernel

theorem step71846 : Forces 13 101 10 [1,3,0,0,6,8,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step130318 : Forces 13 101 11 [1,3,9,0,6,8,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step130319 : Forces 13 101 11 [1,3,9,10,6,8,7,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step205388 : Forces 13 101 12 [1,3,9,0,6,8,7,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step205389 : Forces 13 101 12 [1,3,9,11,6,8,7,10,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step205390 : Forces 13 101 12 [1,3,9,0,6,8,7,10,11,5,0,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step205391 : Forces 13 101 12 [1,3,9,0,6,8,7,10,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step130320 : Forces 13 101 11 [1,3,9,0,6,8,7,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205390⟩, True.intro⟩, step205391⟩, True.intro⟩
  decide +kernel

theorem step130321 : Forces 13 101 11 [1,3,9,0,6,8,7,0,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130322 : Forces 13 101 11 [1,3,9,0,6,8,7,0,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71847 : Forces 13 101 10 [1,3,9,0,6,8,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130320⟩, step130321⟩, True.intro⟩, step130322⟩, True.intro⟩
  decide +kernel

theorem step71848 : Forces 13 101 10 [1,3,0,9,6,8,7,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step130323 : Forces 13 101 11 [1,3,0,0,6,8,7,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130324 : Forces 13 101 11 [1,3,10,0,6,8,7,9,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step130325 : Forces 13 101 11 [1,3,0,10,6,8,7,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step130326 : Forces 13 101 11 [1,3,0,0,6,8,7,9,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130327 : Forces 13 101 11 [1,3,0,0,6,8,7,9,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step71849 : Forces 13 101 10 [1,3,0,0,6,8,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130324⟩, step130325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130326⟩, True.intro⟩, step130327⟩, True.intro⟩
  decide +kernel

theorem step71850 : Forces 13 101 10 [1,3,0,0,6,8,7,0,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step71851 : Forces 13 101 10 [1,3,0,0,6,8,7,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33434 : Forces 13 101 9 [1,3,0,0,6,8,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71847⟩, step71848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71849⟩, step71850⟩, True.intro⟩, step71851⟩, True.intro⟩
  decide +kernel

theorem step71852 : Forces 13 101 10 [1,3,0,0,6,0,7,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step130328 : Forces 13 101 11 [1,3,9,0,6,0,7,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step130329 : Forces 13 101 11 [1,3,9,10,6,0,7,8,0,5,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step205392 : Forces 13 101 12 [1,3,9,0,6,10,7,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step205393 : Forces 13 101 12 [1,3,9,11,6,10,7,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step205394 : Forces 13 101 12 [1,3,9,0,6,10,7,8,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205395 : Forces 13 101 12 [1,3,9,0,6,10,7,8,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step130330 : Forces 13 101 11 [1,3,9,0,6,10,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205394⟩, True.intro⟩, step205395⟩, True.intro⟩
  decide +kernel

theorem step130331 : Forces 13 101 11 [1,3,9,0,6,0,7,8,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130332 : Forces 13 101 11 [1,3,9,0,6,0,7,8,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71853 : Forces 13 101 10 [1,3,9,0,6,0,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130329⟩, True.intro⟩, step130330⟩, True.intro⟩, True.intro⟩, step130331⟩, True.intro⟩, step130332⟩, True.intro⟩
  decide +kernel

theorem step71854 : Forces 13 101 10 [1,3,0,9,6,0,7,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step71855 : Forces 13 101 10 [1,3,0,0,6,9,7,8,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step71856 : Forces 13 101 10 [1,3,0,0,6,0,7,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step130333 : Forces 13 101 11 [1,3,0,0,6,0,7,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step130334 : Forces 13 101 11 [1,3,10,0,6,0,7,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130335 : Forces 13 101 11 [1,3,0,10,6,0,7,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step130336 : Forces 13 101 11 [1,3,0,0,6,10,7,8,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step130337 : Forces 13 101 11 [1,3,0,0,6,0,7,8,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step71857 : Forces 13 101 10 [1,3,0,0,6,0,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step130333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130334⟩, step130335⟩, True.intro⟩, step130336⟩, True.intro⟩, True.intro⟩, step130337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33435 : Forces 13 101 9 [1,3,0,0,6,0,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71853⟩, step71854⟩, True.intro⟩, step71855⟩, True.intro⟩, True.intro⟩, step71856⟩, True.intro⟩, step71857⟩, True.intro⟩
  decide +kernel

theorem step71858 : Forces 13 101 10 [1,3,0,0,6,0,7,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71859 : Forces 13 101 10 [1,3,9,0,6,0,7,0,8,5,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step130338 : Forces 13 101 11 [1,3,0,9,6,0,7,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130339 : Forces 13 101 11 [1,3,10,9,6,0,7,0,8,5,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step205396 : Forces 13 101 12 [1,3,0,9,6,10,7,0,8,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205397 : Forces 13 101 12 [1,3,11,9,6,10,7,0,8,5,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step205398 : Forces 13 101 12 [1,3,0,9,6,10,7,11,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205399 : Forces 13 101 12 [1,3,0,9,6,10,7,0,8,5,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step130340 : Forces 13 101 11 [1,3,0,9,6,10,7,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step205396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205398⟩, True.intro⟩, True.intro⟩, step205399⟩, True.intro⟩
  decide +kernel

theorem step130341 : Forces 13 101 11 [1,3,0,9,6,0,7,10,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step130342 : Forces 13 101 11 [1,3,0,9,6,0,7,0,8,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71860 : Forces 13 101 10 [1,3,0,9,6,0,7,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step130338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130339⟩, True.intro⟩, True.intro⟩, step130340⟩, True.intro⟩, step130341⟩, True.intro⟩, True.intro⟩, step130342⟩, True.intro⟩
  decide +kernel

theorem step130343 : Forces 13 101 11 [1,3,0,0,6,9,7,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step130344 : Forces 13 101 11 [1,3,10,0,6,9,7,0,8,5,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step130345 : Forces 13 101 11 [1,3,0,10,6,9,7,0,8,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step130346 : Forces 13 101 11 [1,3,0,0,6,9,7,10,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130347 : Forces 13 101 11 [1,3,0,0,6,9,7,0,8,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71861 : Forces 13 101 10 [1,3,0,0,6,9,7,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step130343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130344⟩, step130345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130346⟩, True.intro⟩, True.intro⟩, step130347⟩, True.intro⟩
  decide +kernel

theorem step71862 : Forces 13 101 10 [1,3,0,0,6,0,7,9,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step130348 : Forces 13 101 11 [1,3,0,0,6,0,7,0,8,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step130349 : Forces 13 101 11 [1,3,10,0,6,0,7,0,8,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130350 : Forces 13 101 11 [1,3,0,10,6,0,7,0,8,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step130351 : Forces 13 101 11 [1,3,0,0,6,10,7,0,8,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step130352 : Forces 13 101 11 [1,3,0,0,6,0,7,10,8,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step71863 : Forces 13 101 10 [1,3,0,0,6,0,7,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step130348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130349⟩, step130350⟩, True.intro⟩, step130351⟩, True.intro⟩, step130352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33436 : Forces 13 101 9 [1,3,0,0,6,0,7,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step71858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71859⟩, step71860⟩, True.intro⟩, step71861⟩, True.intro⟩, step71862⟩, True.intro⟩, True.intro⟩, step71863⟩, True.intro⟩
  decide +kernel

theorem step71864 : Forces 13 101 10 [1,3,0,0,6,0,7,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71865 : Forces 13 101 10 [1,3,9,0,6,0,7,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step71866 : Forces 13 101 10 [1,3,0,9,6,0,7,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step71867 : Forces 13 101 10 [1,3,0,0,6,9,7,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step205400 : Forces 13 101 12 [1,3,0,0,6,0,7,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step205401 : Forces 13 101 12 [1,3,11,0,6,0,7,9,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296466 : Forces 13 101 13 [1,3,0,11,6,0,7,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296467 : Forces 13 101 13 [1,3,12,11,6,0,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416413 : Forces 13 101 15 [1,3,0,11,6,12,7,9,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416414 : Forces 13 101 15 [1,3,14,11,6,12,7,9,0,5,8,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step416415 : Forces 13 101 15 [1,3,0,11,6,12,7,9,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step373713 : Forces 13 101 14 [1,3,0,11,6,12,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step416413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296468 : Forces 13 101 13 [1,3,0,11,6,12,7,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373713
  decide +kernel

theorem step296469 : Forces 13 101 13 [1,3,0,11,6,0,7,9,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205402 : Forces 13 101 12 [1,3,0,11,6,0,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step296466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296467⟩, True.intro⟩, True.intro⟩, step296468⟩, True.intro⟩, True.intro⟩, step296469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296470 : Forces 13 101 13 [1,3,0,0,6,11,7,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step296471 : Forces 13 101 13 [1,3,12,0,6,11,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296472 : Forces 13 101 13 [1,3,0,12,6,11,7,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296473 : Forces 13 101 13 [1,3,0,0,6,11,7,9,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step205403 : Forces 13 101 12 [1,3,0,0,6,11,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step296470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296471⟩, step296472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205404 : Forces 13 101 12 [1,3,0,0,6,0,7,9,11,5,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130353 : Forces 13 101 11 [1,3,0,0,6,0,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step205400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205401⟩, step205402⟩, True.intro⟩, step205403⟩, True.intro⟩, True.intro⟩, step205404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71868 : Forces 13 101 10 [1,3,0,0,6,0,7,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130353
  decide +kernel

theorem step205405 : Forces 13 101 12 [1,3,0,0,6,0,7,0,9,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step205406 : Forces 13 101 12 [1,3,11,0,6,0,7,0,9,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296474 : Forces 13 101 13 [1,3,0,11,6,0,7,0,9,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296475 : Forces 13 101 13 [1,3,12,11,6,0,7,0,9,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296476 : Forces 13 101 13 [1,3,0,11,6,12,7,0,9,5,8,2] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step296477 : Forces 13 101 13 [1,3,0,11,6,0,7,12,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step205407 : Forces 13 101 12 [1,3,0,11,6,0,7,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step296474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296475⟩, True.intro⟩, True.intro⟩, step296476⟩, True.intro⟩, step296477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205408 : Forces 13 101 12 [1,3,0,0,6,11,7,0,9,5,8,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step205409 : Forces 13 101 12 [1,3,0,0,6,0,7,11,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step130354 : Forces 13 101 11 [1,3,0,0,6,0,7,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step205405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205406⟩, step205407⟩, True.intro⟩, step205408⟩, True.intro⟩, step205409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71869 : Forces 13 101 10 [1,3,0,0,6,0,7,0,9,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130354
  decide +kernel

theorem step33437 : Forces 13 101 9 [1,3,0,0,6,0,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step71864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71865⟩, step71866⟩, True.intro⟩, step71867⟩, True.intro⟩, step71868⟩, step71869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14719 : Forces 13 101 8 [1,3,0,0,6,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33432⟩, step33433⟩, True.intro⟩, step33434⟩, True.intro⟩, step33435⟩, step33436⟩, True.intro⟩, step33437⟩, True.intro⟩
  decide +kernel

theorem step33438 : Forces 13 101 9 [1,3,0,0,6,0,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step71870 : Forces 13 101 10 [1,3,8,0,6,0,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step71871 : Forces 13 101 10 [1,3,8,9,6,0,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step130355 : Forces 13 101 11 [1,3,8,0,6,9,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step130356 : Forces 13 101 11 [1,3,8,10,6,9,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373714 : Forces 13 101 14 [1,3,8,0,6,9,10,7,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373715 : Forces 13 101 14 [1,3,8,13,6,9,10,7,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step373716 : Forces 13 101 14 [1,3,8,0,6,9,10,7,13,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step373717 : Forces 13 101 14 [1,3,8,0,6,9,10,7,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296478 : Forces 13 101 13 [1,3,8,0,6,9,10,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step373714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373716⟩, True.intro⟩, step373717⟩, True.intro⟩
  decide +kernel

theorem step205410 : Forces 13 101 12 [1,3,8,0,6,9,10,7,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296478
  decide +kernel

theorem step130357 : Forces 13 101 11 [1,3,8,0,6,9,10,7,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205410
  decide +kernel

theorem step130358 : Forces 13 101 11 [1,3,8,0,6,9,0,7,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130359 : Forces 13 101 11 [1,3,8,0,6,9,0,7,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71872 : Forces 13 101 10 [1,3,8,0,6,9,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130356⟩, True.intro⟩, True.intro⟩, step130357⟩, True.intro⟩, step130358⟩, True.intro⟩, step130359⟩, True.intro⟩
  decide +kernel

theorem step130360 : Forces 13 101 11 [1,3,8,0,6,0,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step130361 : Forces 13 101 11 [1,3,8,10,6,0,9,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step130362 : Forces 13 101 11 [1,3,8,0,6,10,9,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130363 : Forces 13 101 11 [1,3,8,0,6,0,9,7,10,5,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step130364 : Forces 13 101 11 [1,3,8,0,6,0,9,7,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71873 : Forces 13 101 10 [1,3,8,0,6,0,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130361⟩, True.intro⟩, step130362⟩, True.intro⟩, True.intro⟩, step130363⟩, True.intro⟩, step130364⟩, True.intro⟩
  decide +kernel

theorem step71874 : Forces 13 101 10 [1,3,8,0,6,0,0,7,9,5,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step71875 : Forces 13 101 10 [1,3,8,0,6,0,0,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33439 : Forces 13 101 9 [1,3,8,0,6,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step71870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71871⟩, True.intro⟩, step71872⟩, step71873⟩, True.intro⟩, step71874⟩, True.intro⟩, step71875⟩, True.intro⟩
  decide +kernel

theorem step71876 : Forces 13 101 10 [1,3,0,8,6,0,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step71877 : Forces 13 101 10 [1,3,9,8,6,0,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step130365 : Forces 13 101 11 [1,3,0,8,6,9,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130366 : Forces 13 101 11 [1,3,10,8,6,9,0,7,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step205411 : Forces 13 101 12 [1,3,0,8,6,9,10,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205412 : Forces 13 101 12 [1,3,11,8,6,9,10,7,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step205413 : Forces 13 101 12 [1,3,0,8,6,9,10,7,11,5,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step296479 : Forces 13 101 13 [1,3,0,8,6,9,10,7,0,5,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step296480 : Forces 13 101 13 [1,3,12,8,6,9,10,7,0,5,11,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step296481 : Forces 13 101 13 [1,3,0,8,6,9,10,7,12,5,11,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205414 : Forces 13 101 12 [1,3,0,8,6,9,10,7,0,5,11,2] [] Required := by
  refine splitGap ?_ step296479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130367 : Forces 13 101 11 [1,3,0,8,6,9,10,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205413⟩, True.intro⟩, step205414⟩, True.intro⟩
  decide +kernel

theorem step130368 : Forces 13 101 11 [1,3,0,8,6,9,0,7,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130369 : Forces 13 101 11 [1,3,0,8,6,9,0,7,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71878 : Forces 13 101 10 [1,3,0,8,6,9,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130367⟩, True.intro⟩, step130368⟩, True.intro⟩, step130369⟩, True.intro⟩
  decide +kernel

theorem step130370 : Forces 13 101 11 [1,3,0,8,6,0,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130371 : Forces 13 101 11 [1,3,10,8,6,0,9,7,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step130372 : Forces 13 101 11 [1,3,0,8,6,10,9,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130373 : Forces 13 101 11 [1,3,0,8,6,0,9,7,10,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step205415 : Forces 13 101 12 [1,3,0,8,6,0,9,7,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step205416 : Forces 13 101 12 [1,3,11,8,6,0,9,7,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step205417 : Forces 13 101 12 [1,3,0,8,6,11,9,7,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step205418 : Forces 13 101 12 [1,3,0,8,6,0,9,7,11,5,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130374 : Forces 13 101 11 [1,3,0,8,6,0,9,7,0,5,10,2] [] Required := by
  refine splitGap ?_ step205415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205416⟩, True.intro⟩, True.intro⟩, step205417⟩, True.intro⟩, True.intro⟩, step205418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71879 : Forces 13 101 10 [1,3,0,8,6,0,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130371⟩, True.intro⟩, True.intro⟩, step130372⟩, True.intro⟩, True.intro⟩, step130373⟩, True.intro⟩, step130374⟩, True.intro⟩
  decide +kernel

theorem step71880 : Forces 13 101 10 [1,3,0,8,6,0,0,7,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step71881 : Forces 13 101 10 [1,3,0,8,6,0,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step33440 : Forces 13 101 9 [1,3,0,8,6,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step71876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71877⟩, True.intro⟩, True.intro⟩, step71878⟩, step71879⟩, True.intro⟩, step71880⟩, True.intro⟩, step71881⟩, True.intro⟩
  decide +kernel

theorem step71882 : Forces 13 101 10 [1,3,0,0,6,8,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step130375 : Forces 13 101 11 [1,3,9,0,6,8,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step130376 : Forces 13 101 11 [1,3,9,10,6,8,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step205419 : Forces 13 101 12 [1,3,9,0,6,8,10,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step205420 : Forces 13 101 12 [1,3,9,11,6,8,10,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step205421 : Forces 13 101 12 [1,3,9,0,6,8,10,7,11,5,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step205422 : Forces 13 101 12 [1,3,9,0,6,8,10,7,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step130377 : Forces 13 101 11 [1,3,9,0,6,8,10,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205421⟩, True.intro⟩, step205422⟩, True.intro⟩
  decide +kernel

theorem step130378 : Forces 13 101 11 [1,3,9,0,6,8,0,7,10,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x19316a18b48c5a0a92730839468c41852082902),(834,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step130379 : Forces 13 101 11 [1,3,9,0,6,8,0,7,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71883 : Forces 13 101 10 [1,3,9,0,6,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130376⟩, True.intro⟩, True.intro⟩, step130377⟩, True.intro⟩, step130378⟩, True.intro⟩, step130379⟩, True.intro⟩
  decide +kernel

theorem step130380 : Forces 13 101 11 [1,3,0,9,6,8,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130381 : Forces 13 101 11 [1,3,10,9,6,8,0,7,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step205423 : Forces 13 101 12 [1,3,0,9,6,8,10,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205424 : Forces 13 101 12 [1,3,11,9,6,8,10,7,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step205425 : Forces 13 101 12 [1,3,0,9,6,8,10,7,11,5,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step205426 : Forces 13 101 12 [1,3,0,9,6,8,10,7,0,5,11,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step130382 : Forces 13 101 11 [1,3,0,9,6,8,10,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205425⟩, True.intro⟩, step205426⟩, True.intro⟩
  decide +kernel

theorem step130383 : Forces 13 101 11 [1,3,0,9,6,8,0,7,10,5,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step130384 : Forces 13 101 11 [1,3,0,9,6,8,0,7,0,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71884 : Forces 13 101 10 [1,3,0,9,6,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130382⟩, True.intro⟩, step130383⟩, True.intro⟩, step130384⟩, True.intro⟩
  decide +kernel

theorem step130385 : Forces 13 101 11 [1,3,0,0,6,8,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130386 : Forces 13 101 11 [1,3,10,0,6,8,9,7,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step130387 : Forces 13 101 11 [1,3,0,10,6,8,9,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step130388 : Forces 13 101 11 [1,3,0,0,6,8,9,7,10,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step130389 : Forces 13 101 11 [1,3,0,0,6,8,9,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step71885 : Forces 13 101 10 [1,3,0,0,6,8,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130386⟩, step130387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130388⟩, True.intro⟩, step130389⟩, True.intro⟩
  decide +kernel

theorem step71886 : Forces 13 101 10 [1,3,0,0,6,8,0,7,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step71887 : Forces 13 101 10 [1,3,0,0,6,8,0,7,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33441 : Forces 13 101 9 [1,3,0,0,6,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step71882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71883⟩, step71884⟩, True.intro⟩, True.intro⟩, step71885⟩, True.intro⟩, step71886⟩, True.intro⟩, step71887⟩, True.intro⟩
  decide +kernel

theorem step71888 : Forces 13 101 10 [1,3,0,0,6,0,8,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step130390 : Forces 13 101 11 [1,3,9,0,6,0,8,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step130391 : Forces 13 101 11 [1,3,9,10,6,0,8,7,0,5,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step205427 : Forces 13 101 12 [1,3,9,0,6,10,8,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step205428 : Forces 13 101 12 [1,3,9,11,6,10,8,7,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step205429 : Forces 13 101 12 [1,3,9,0,6,10,8,7,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205430 : Forces 13 101 12 [1,3,9,0,6,10,8,7,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step130392 : Forces 13 101 11 [1,3,9,0,6,10,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205429⟩, True.intro⟩, step205430⟩, True.intro⟩
  decide +kernel

theorem step130393 : Forces 13 101 11 [1,3,9,0,6,0,8,7,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130394 : Forces 13 101 11 [1,3,9,0,6,0,8,7,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71889 : Forces 13 101 10 [1,3,9,0,6,0,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130391⟩, True.intro⟩, step130392⟩, True.intro⟩, True.intro⟩, step130393⟩, True.intro⟩, step130394⟩, True.intro⟩
  decide +kernel

theorem step71890 : Forces 13 101 10 [1,3,0,9,6,0,8,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step71891 : Forces 13 101 10 [1,3,0,0,6,9,8,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step71892 : Forces 13 101 10 [1,3,0,0,6,0,8,7,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step130395 : Forces 13 101 11 [1,3,0,0,6,0,8,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step130396 : Forces 13 101 11 [1,3,10,0,6,0,8,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130397 : Forces 13 101 11 [1,3,0,10,6,0,8,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step130398 : Forces 13 101 11 [1,3,0,0,6,10,8,7,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step130399 : Forces 13 101 11 [1,3,0,0,6,0,8,7,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step71893 : Forces 13 101 10 [1,3,0,0,6,0,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step130395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130396⟩, step130397⟩, True.intro⟩, step130398⟩, True.intro⟩, True.intro⟩, step130399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33442 : Forces 13 101 9 [1,3,0,0,6,0,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step71888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71889⟩, step71890⟩, True.intro⟩, step71891⟩, True.intro⟩, True.intro⟩, step71892⟩, True.intro⟩, step71893⟩, True.intro⟩
  decide +kernel

theorem step33443 : Forces 13 101 9 [1,3,0,0,6,0,0,7,8,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step71894 : Forces 13 101 10 [1,3,0,0,6,0,0,7,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step71895 : Forces 13 101 10 [1,3,9,0,6,0,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step71896 : Forces 13 101 10 [1,3,0,9,6,0,0,7,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step71897 : Forces 13 101 10 [1,3,0,0,6,9,0,7,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step205431 : Forces 13 101 12 [1,3,0,0,6,0,9,7,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step205432 : Forces 13 101 12 [1,3,11,0,6,0,9,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296482 : Forces 13 101 13 [1,3,0,11,6,0,9,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296483 : Forces 13 101 13 [1,3,12,11,6,0,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416416 : Forces 13 101 15 [1,3,0,11,6,12,9,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416417 : Forces 13 101 15 [1,3,14,11,6,12,9,7,0,5,8,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step416418 : Forces 13 101 15 [1,3,0,11,6,12,9,7,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step373718 : Forces 13 101 14 [1,3,0,11,6,12,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step416416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296484 : Forces 13 101 13 [1,3,0,11,6,12,9,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373718
  decide +kernel

theorem step296485 : Forces 13 101 13 [1,3,0,11,6,0,9,7,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205433 : Forces 13 101 12 [1,3,0,11,6,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step296482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296483⟩, True.intro⟩, True.intro⟩, step296484⟩, True.intro⟩, True.intro⟩, step296485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296486 : Forces 13 101 13 [1,3,0,0,6,11,9,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step296487 : Forces 13 101 13 [1,3,12,0,6,11,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416419 : Forces 13 101 15 [1,3,0,12,6,11,9,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416420 : Forces 13 101 15 [1,3,14,12,6,11,9,7,0,5,8,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step416421 : Forces 13 101 15 [1,3,0,12,6,11,9,7,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step373719 : Forces 13 101 14 [1,3,0,12,6,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step416419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296488 : Forces 13 101 13 [1,3,0,12,6,11,9,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373719
  decide +kernel

theorem step296489 : Forces 13 101 13 [1,3,0,0,6,11,9,7,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step205434 : Forces 13 101 12 [1,3,0,0,6,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step296486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296487⟩, step296488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205435 : Forces 13 101 12 [1,3,0,0,6,0,9,7,11,5,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130400 : Forces 13 101 11 [1,3,0,0,6,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step205431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205432⟩, step205433⟩, True.intro⟩, step205434⟩, True.intro⟩, True.intro⟩, step205435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71898 : Forces 13 101 10 [1,3,0,0,6,0,9,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130400
  decide +kernel

theorem step71899 : Forces 13 101 10 [1,3,0,0,6,0,0,7,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step33444 : Forces 13 101 9 [1,3,0,0,6,0,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step71894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71895⟩, step71896⟩, True.intro⟩, step71897⟩, step71898⟩, True.intro⟩, step71899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14720 : Forces 13 101 8 [1,3,0,0,6,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step33438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33439⟩, step33440⟩, True.intro⟩, step33441⟩, step33442⟩, True.intro⟩, step33443⟩, True.intro⟩, step33444⟩, True.intro⟩
  decide +kernel

end Pure13L101
