import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44864 : Forces 13 101 9 [2,1,0,0,7,0,5,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44865 : Forces 13 101 9 [2,1,8,0,7,0,5,0,0,0,6,4] [] Required := by
  refine priced 10002 [(968,p 0x32ca64a0e44731468a41852082902),(1290,p 0x2a9a2420e3c63142108),(323,p 0x154c8420318c),(2258,p 0xaa64210),(322,p 0x2a4a52)] ?_
  decide +kernel

theorem step92453 : Forces 13 101 10 [2,1,0,8,7,0,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92454 : Forces 13 101 10 [2,1,9,8,7,0,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237462 : Forces 13 101 12 [2,1,0,8,7,9,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step237463 : Forces 13 101 12 [2,1,11,8,7,9,5,0,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step237464 : Forces 13 101 12 [2,1,0,8,7,9,5,11,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step237465 : Forces 13 101 12 [2,1,0,8,7,9,5,0,11,0,6,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step237466 : Forces 13 101 12 [2,1,0,8,7,9,5,0,0,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155669 : Forces 13 101 11 [2,1,0,8,7,9,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step237462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237464⟩, step237465⟩, step237466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92455 : Forces 13 101 10 [2,1,0,8,7,9,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155669
  decide +kernel

theorem step92456 : Forces 13 101 10 [2,1,0,8,7,0,5,9,0,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step237467 : Forces 13 101 12 [2,1,0,8,7,0,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237468 : Forces 13 101 12 [2,1,11,8,7,0,5,0,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step332948 : Forces 13 101 13 [2,1,0,8,7,11,5,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332949 : Forces 13 101 13 [2,1,12,8,7,11,5,0,9,0,6,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step332950 : Forces 13 101 13 [2,1,0,8,7,11,5,12,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332951 : Forces 13 101 13 [2,1,0,8,7,11,5,0,9,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step237469 : Forces 13 101 12 [2,1,0,8,7,11,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step332948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332950⟩, True.intro⟩, step332951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237470 : Forces 13 101 12 [2,1,0,8,7,0,5,11,9,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332952 : Forces 13 101 13 [2,1,0,8,7,0,5,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332953 : Forces 13 101 13 [2,1,12,8,7,0,5,0,9,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step332954 : Forces 13 101 13 [2,1,0,8,7,12,5,0,9,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step332955 : Forces 13 101 13 [2,1,0,8,7,0,5,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step237471 : Forces 13 101 12 [2,1,0,8,7,0,5,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step332952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332953⟩, True.intro⟩, True.intro⟩, step332954⟩, True.intro⟩, step332955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155670 : Forces 13 101 11 [2,1,0,8,7,0,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step237467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237468⟩, True.intro⟩, True.intro⟩, step237469⟩, True.intro⟩, step237470⟩, True.intro⟩, step237471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92457 : Forces 13 101 10 [2,1,0,8,7,0,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155670
  decide +kernel

theorem step92458 : Forces 13 101 10 [2,1,0,8,7,0,5,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step44866 : Forces 13 101 9 [2,1,0,8,7,0,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92454⟩, True.intro⟩, True.intro⟩, step92455⟩, True.intro⟩, step92456⟩, step92457⟩, step92458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92459 : Forces 13 101 10 [2,1,0,0,7,8,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step92460 : Forces 13 101 10 [2,1,9,0,7,8,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237472 : Forces 13 101 12 [2,1,0,9,7,8,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step237473 : Forces 13 101 12 [2,1,11,9,7,8,5,0,0,0,6,4] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step237474 : Forces 13 101 12 [2,1,0,9,7,8,5,11,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step237475 : Forces 13 101 12 [2,1,0,9,7,8,5,0,11,0,6,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step332956 : Forces 13 101 13 [2,1,0,9,7,8,5,0,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step332957 : Forces 13 101 13 [2,1,12,9,7,8,5,0,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step332958 : Forces 13 101 13 [2,1,0,9,7,8,5,12,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step332959 : Forces 13 101 13 [2,1,0,9,7,8,5,0,12,11,6,4] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step237476 : Forces 13 101 12 [2,1,0,9,7,8,5,0,0,11,6,4] [] Required := by
  refine splitGap ?_ step332956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332958⟩, step332959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155671 : Forces 13 101 11 [2,1,0,9,7,8,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step237472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237474⟩, step237475⟩, step237476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92461 : Forces 13 101 10 [2,1,0,9,7,8,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155671
  decide +kernel

theorem step92462 : Forces 13 101 10 [2,1,0,0,7,8,5,9,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237477 : Forces 13 101 12 [2,1,0,0,7,8,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237478 : Forces 13 101 12 [2,1,11,0,7,8,5,0,9,0,6,4] [] Required := by
  refine priced 2 [(1,p 0x529444841c2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step332960 : Forces 13 101 13 [2,1,0,11,7,8,5,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332961 : Forces 13 101 13 [2,1,12,11,7,8,5,0,9,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step332962 : Forces 13 101 13 [2,1,0,11,7,8,5,12,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332963 : Forces 13 101 13 [2,1,0,11,7,8,5,0,9,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step237479 : Forces 13 101 12 [2,1,0,11,7,8,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step332960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332962⟩, True.intro⟩, step332963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237480 : Forces 13 101 12 [2,1,0,0,7,8,5,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step237481 : Forces 13 101 12 [2,1,0,0,7,8,5,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step155672 : Forces 13 101 11 [2,1,0,0,7,8,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step237477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237478⟩, step237479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237480⟩, True.intro⟩, step237481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92463 : Forces 13 101 10 [2,1,0,0,7,8,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155672
  decide +kernel

theorem step92464 : Forces 13 101 10 [2,1,0,0,7,8,5,0,0,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step44867 : Forces 13 101 9 [2,1,0,0,7,8,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92460⟩, step92461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92462⟩, step92463⟩, step92464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92465 : Forces 13 101 10 [2,1,0,0,7,0,5,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92466 : Forces 13 101 10 [2,1,9,0,7,0,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237482 : Forces 13 101 12 [2,1,0,9,7,0,5,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step237483 : Forces 13 101 12 [2,1,11,9,7,0,5,8,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step237484 : Forces 13 101 12 [2,1,0,9,7,11,5,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step237485 : Forces 13 101 12 [2,1,0,9,7,0,5,8,11,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332964 : Forces 13 101 13 [2,1,0,9,7,0,5,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332965 : Forces 13 101 13 [2,1,12,9,7,0,5,8,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step332966 : Forces 13 101 13 [2,1,0,9,7,12,5,8,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step332967 : Forces 13 101 13 [2,1,0,9,7,0,5,8,12,11,6,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step237486 : Forces 13 101 12 [2,1,0,9,7,0,5,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step332964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332965⟩, True.intro⟩, True.intro⟩, step332966⟩, True.intro⟩, True.intro⟩, step332967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155673 : Forces 13 101 11 [2,1,0,9,7,0,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step237482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237483⟩, True.intro⟩, True.intro⟩, step237484⟩, True.intro⟩, True.intro⟩, step237485⟩, step237486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92467 : Forces 13 101 10 [2,1,0,9,7,0,5,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155673
  decide +kernel

theorem step92468 : Forces 13 101 10 [2,1,0,0,7,9,5,8,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237487 : Forces 13 101 12 [2,1,0,0,7,0,5,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step237488 : Forces 13 101 12 [2,1,11,0,7,0,5,8,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step237489 : Forces 13 101 12 [2,1,0,11,7,0,5,8,9,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step237490 : Forces 13 101 12 [2,1,0,0,7,11,5,8,9,0,6,4] [] Required := by
  refine priced 9999 [(476,p 0x326292314816a38f2c518828c2),(476,p 0x3262922d4814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step237491 : Forces 13 101 12 [2,1,0,0,7,0,5,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155674 : Forces 13 101 11 [2,1,0,0,7,0,5,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step237487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237488⟩, step237489⟩, True.intro⟩, step237490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92469 : Forces 13 101 10 [2,1,0,0,7,0,5,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155674
  decide +kernel

theorem step237492 : Forces 13 101 12 [2,1,0,0,7,0,5,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237493 : Forces 13 101 12 [2,1,11,0,7,0,5,8,0,9,6,4] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step332968 : Forces 13 101 13 [2,1,0,11,7,0,5,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332969 : Forces 13 101 13 [2,1,12,11,7,0,5,8,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332970 : Forces 13 101 13 [2,1,0,11,7,12,5,8,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step332971 : Forces 13 101 13 [2,1,0,11,7,0,5,8,12,9,6,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step237494 : Forces 13 101 12 [2,1,0,11,7,0,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step332968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332969⟩, True.intro⟩, True.intro⟩, step332970⟩, True.intro⟩, True.intro⟩, step332971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332972 : Forces 13 101 13 [2,1,0,0,7,11,5,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step332973 : Forces 13 101 13 [2,1,12,0,7,11,5,8,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332974 : Forces 13 101 13 [2,1,0,12,7,11,5,8,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step332975 : Forces 13 101 13 [2,1,0,0,7,11,5,8,12,9,6,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step237495 : Forces 13 101 12 [2,1,0,0,7,11,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step332972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332973⟩, step332974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237496 : Forces 13 101 12 [2,1,0,0,7,0,5,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step155675 : Forces 13 101 11 [2,1,0,0,7,0,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step237492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237493⟩, step237494⟩, True.intro⟩, step237495⟩, True.intro⟩, True.intro⟩, step237496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92470 : Forces 13 101 10 [2,1,0,0,7,0,5,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155675
  decide +kernel

theorem step44868 : Forces 13 101 9 [2,1,0,0,7,0,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step92465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92466⟩, step92467⟩, True.intro⟩, step92468⟩, True.intro⟩, True.intro⟩, step92469⟩, step92470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92471 : Forces 13 101 10 [2,1,0,0,7,0,5,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92472 : Forces 13 101 10 [2,1,9,0,7,0,5,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237497 : Forces 13 101 12 [2,1,0,9,7,0,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237498 : Forces 13 101 12 [2,1,11,9,7,0,5,0,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step237499 : Forces 13 101 12 [2,1,0,9,7,11,5,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step237500 : Forces 13 101 12 [2,1,0,9,7,0,5,11,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step332976 : Forces 13 101 13 [2,1,0,9,7,0,5,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332977 : Forces 13 101 13 [2,1,12,9,7,0,5,0,8,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step332978 : Forces 13 101 13 [2,1,0,9,7,12,5,0,8,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step332979 : Forces 13 101 13 [2,1,0,9,7,0,5,12,8,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step237501 : Forces 13 101 12 [2,1,0,9,7,0,5,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step332976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332977⟩, True.intro⟩, True.intro⟩, step332978⟩, True.intro⟩, step332979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155676 : Forces 13 101 11 [2,1,0,9,7,0,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237498⟩, True.intro⟩, True.intro⟩, step237499⟩, True.intro⟩, step237500⟩, True.intro⟩, step237501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92473 : Forces 13 101 10 [2,1,0,9,7,0,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155676
  decide +kernel

theorem step237502 : Forces 13 101 12 [2,1,0,0,7,9,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237503 : Forces 13 101 12 [2,1,11,0,7,9,5,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step332980 : Forces 13 101 13 [2,1,0,11,7,9,5,0,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332981 : Forces 13 101 13 [2,1,12,11,7,9,5,0,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step332982 : Forces 13 101 13 [2,1,0,11,7,9,5,12,8,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332983 : Forces 13 101 13 [2,1,0,11,7,9,5,0,8,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step237504 : Forces 13 101 12 [2,1,0,11,7,9,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step332980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332982⟩, True.intro⟩, step332983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237505 : Forces 13 101 12 [2,1,0,0,7,9,5,11,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step237506 : Forces 13 101 12 [2,1,0,0,7,9,5,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155677 : Forces 13 101 11 [2,1,0,0,7,9,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237503⟩, step237504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237505⟩, True.intro⟩, step237506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92474 : Forces 13 101 10 [2,1,0,0,7,9,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155677
  decide +kernel

theorem step237507 : Forces 13 101 12 [2,1,0,0,7,0,5,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step237508 : Forces 13 101 12 [2,1,11,0,7,0,5,9,8,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step237509 : Forces 13 101 12 [2,1,0,11,7,0,5,9,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step237510 : Forces 13 101 12 [2,1,0,0,7,11,5,9,8,0,6,4] [] Required := by
  refine priced 9999 [(476,p 0x326292314816a38f2c518828c2),(476,p 0x3262922d4814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step237511 : Forces 13 101 12 [2,1,0,0,7,0,5,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155678 : Forces 13 101 11 [2,1,0,0,7,0,5,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step237507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237508⟩, step237509⟩, True.intro⟩, step237510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92475 : Forces 13 101 10 [2,1,0,0,7,0,5,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155678
  decide +kernel

theorem step237512 : Forces 13 101 12 [2,1,0,0,7,0,5,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step237513 : Forces 13 101 12 [2,1,11,0,7,0,5,0,8,9,6,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step332984 : Forces 13 101 13 [2,1,0,11,7,0,5,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332985 : Forces 13 101 13 [2,1,12,11,7,0,5,0,8,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332986 : Forces 13 101 13 [2,1,0,11,7,12,5,0,8,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step332987 : Forces 13 101 13 [2,1,0,11,7,0,5,12,8,9,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step237514 : Forces 13 101 12 [2,1,0,11,7,0,5,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step332984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332985⟩, True.intro⟩, True.intro⟩, step332986⟩, True.intro⟩, step332987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237515 : Forces 13 101 12 [2,1,0,0,7,11,5,0,8,9,6,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step237516 : Forces 13 101 12 [2,1,0,0,7,0,5,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step155679 : Forces 13 101 11 [2,1,0,0,7,0,5,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step237512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237513⟩, step237514⟩, True.intro⟩, step237515⟩, True.intro⟩, step237516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92476 : Forces 13 101 10 [2,1,0,0,7,0,5,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155679
  decide +kernel

theorem step44869 : Forces 13 101 9 [2,1,0,0,7,0,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step92471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92472⟩, step92473⟩, True.intro⟩, step92474⟩, True.intro⟩, step92475⟩, True.intro⟩, step92476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92477 : Forces 13 101 10 [2,1,0,0,7,0,5,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92478 : Forces 13 101 10 [2,1,9,0,7,0,5,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237517 : Forces 13 101 12 [2,1,0,9,7,0,5,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237518 : Forces 13 101 12 [2,1,11,9,7,0,5,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237519 : Forces 13 101 12 [2,1,0,9,7,11,5,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step237520 : Forces 13 101 12 [2,1,0,9,7,0,5,11,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step332988 : Forces 13 101 13 [2,1,0,9,7,0,5,0,11,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332989 : Forces 13 101 13 [2,1,12,9,7,0,5,0,11,8,6,4] [] Required := by
  refine collision 1 5 8 12 29 ?_
  decide +kernel

theorem step332990 : Forces 13 101 13 [2,1,0,9,7,12,5,0,11,8,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step332991 : Forces 13 101 13 [2,1,0,9,7,0,5,12,11,8,6,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step237521 : Forces 13 101 12 [2,1,0,9,7,0,5,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step332988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332989⟩, True.intro⟩, True.intro⟩, step332990⟩, True.intro⟩, step332991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155680 : Forces 13 101 11 [2,1,0,9,7,0,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step237517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237518⟩, True.intro⟩, True.intro⟩, step237519⟩, True.intro⟩, step237520⟩, step237521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92479 : Forces 13 101 10 [2,1,0,9,7,0,5,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155680
  decide +kernel

theorem step92480 : Forces 13 101 10 [2,1,0,0,7,9,5,0,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step92481 : Forces 13 101 10 [2,1,0,0,7,0,5,9,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step237522 : Forces 13 101 12 [2,1,0,0,7,0,5,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step237523 : Forces 13 101 12 [2,1,11,0,7,0,5,0,9,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237524 : Forces 13 101 12 [2,1,0,11,7,0,5,0,9,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step237525 : Forces 13 101 12 [2,1,0,0,7,11,5,0,9,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step237526 : Forces 13 101 12 [2,1,0,0,7,0,5,11,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step155681 : Forces 13 101 11 [2,1,0,0,7,0,5,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step237522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237523⟩, step237524⟩, True.intro⟩, step237525⟩, True.intro⟩, step237526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92482 : Forces 13 101 10 [2,1,0,0,7,0,5,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155681
  decide +kernel

theorem step44870 : Forces 13 101 9 [2,1,0,0,7,0,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step92477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92478⟩, step92479⟩, True.intro⟩, step92480⟩, True.intro⟩, step92481⟩, step92482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19899 : Forces 13 101 8 [2,1,0,0,7,0,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44865⟩, step44866⟩, True.intro⟩, step44867⟩, True.intro⟩, step44868⟩, step44869⟩, step44870⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
