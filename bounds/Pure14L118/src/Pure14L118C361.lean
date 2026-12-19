import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30637 : Forces 14 118 11 [1,3,9,0,0,0,7,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step30638 : Forces 14 118 11 [1,3,9,10,0,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x6cd5a8aaa520e44f18a40a51852882942),(1429,p 0xd96b5154c841c79a2948),(714,p 0x4c8420318c)] ?_
  decide +kernel

theorem step56772 : Forces 14 118 12 [1,3,9,0,10,0,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step56773 : Forces 14 118 12 [1,3,9,11,10,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step164442 : Forces 14 118 15 [1,3,9,0,10,11,7,0,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step164443 : Forces 14 118 15 [1,3,9,14,10,11,7,0,0,5,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0x1b356a36b94838a418420a),(550,p 0x1b356a36b948389418420a),(31,p 0x1b356a36a948389418420a),(168,p 0xd9ab51954941c420c),(321,p 0xd9ab51554941c420c),(107,p 0xd9ab51554841c420c),(31,p 0x2a4210),(382,p 0x4210)] ?_
  decide +kernel

theorem step164444 : Forces 14 118 15 [1,3,9,0,10,11,7,14,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step175206 : Forces 14 118 16 [1,3,9,0,10,11,7,0,14,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step175207 : Forces 14 118 16 [1,3,9,15,10,11,7,0,14,5,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step181727 : Forces 14 118 17 [1,3,9,0,10,11,7,15,14,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181728 : Forces 14 118 17 [1,3,9,16,10,11,7,15,14,5,0,6,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step181729 : Forces 14 118 17 [1,3,9,0,10,11,7,15,14,5,16,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step175208 : Forces 14 118 16 [1,3,9,0,10,11,7,15,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step181727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175209 : Forces 14 118 16 [1,3,9,0,10,11,7,0,14,5,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step164445 : Forces 14 118 15 [1,3,9,0,10,11,7,0,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step175206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175208⟩, True.intro⟩, True.intro⟩, step175209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164446 : Forces 14 118 15 [1,3,9,0,10,11,7,0,0,5,14,6,2] [] Required := by
  refine priced 4 [(1,p 0x5512107162106),(1,p 0x1544841c2108)] ?_
  decide +kernel

theorem step138701 : Forces 14 118 14 [1,3,9,0,10,11,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164444⟩, step164445⟩, True.intro⟩, step164446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97457 : Forces 14 118 13 [1,3,9,0,10,11,7,0,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138701
  decide +kernel

theorem step56774 : Forces 14 118 12 [1,3,9,0,10,11,7,0,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step97457
  decide +kernel

theorem step164447 : Forces 14 118 15 [1,3,9,0,10,0,7,11,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step164448 : Forces 14 118 15 [1,3,9,14,10,0,7,11,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step175210 : Forces 14 118 16 [1,3,9,0,10,14,7,11,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175211 : Forces 14 118 16 [1,3,9,15,10,14,7,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step175212 : Forces 14 118 16 [1,3,9,0,10,14,7,11,15,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step175213 : Forces 14 118 16 [1,3,9,0,10,14,7,11,0,5,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step164449 : Forces 14 118 15 [1,3,9,0,10,14,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175212⟩, True.intro⟩, step175213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164450 : Forces 14 118 15 [1,3,9,0,10,0,7,11,14,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902)] ?_
  decide +kernel

theorem step164451 : Forces 14 118 15 [1,3,9,0,10,0,7,11,0,5,14,6,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step138702 : Forces 14 118 14 [1,3,9,0,10,0,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164448⟩, True.intro⟩, step164449⟩, True.intro⟩, True.intro⟩, step164450⟩, True.intro⟩, step164451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97458 : Forces 14 118 13 [1,3,9,0,10,0,7,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138702
  decide +kernel

theorem step56775 : Forces 14 118 12 [1,3,9,0,10,0,7,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step97458
  decide +kernel

theorem step56776 : Forces 14 118 12 [1,3,9,0,10,0,7,0,11,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step56777 : Forces 14 118 12 [1,3,9,0,10,0,7,0,0,5,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0xdae520e44831458a41852082902),(1429,p 0x2a890838f1cc5162106)] ?_
  decide +kernel

theorem step30639 : Forces 14 118 11 [1,3,9,0,10,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56773⟩, True.intro⟩, step56774⟩, True.intro⟩, step56775⟩, step56776⟩, True.intro⟩, step56777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56778 : Forces 14 118 12 [1,3,9,0,0,10,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step56779 : Forces 14 118 12 [1,3,9,11,0,10,7,0,0,5,0,6,2] [] Required := by
  refine priced 10001 [(833,p 0x6cd5a8aaa4a0e21061e3148),(834,p 0x3662d455121071a2948),(833,p 0x5ad6548420294a),(2500,p 0x4c8420294a)] ?_
  decide +kernel

theorem step164452 : Forces 14 118 15 [1,3,9,0,11,10,7,0,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step164453 : Forces 14 118 15 [1,3,9,14,11,10,7,0,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51554941c420c)] ?_
  decide +kernel

theorem step164454 : Forces 14 118 15 [1,3,9,0,11,10,7,14,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step175214 : Forces 14 118 16 [1,3,9,0,11,10,7,0,14,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step175215 : Forces 14 118 16 [1,3,9,15,11,10,7,0,14,5,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step181730 : Forces 14 118 17 [1,3,9,0,11,10,7,15,14,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181731 : Forces 14 118 17 [1,3,9,16,11,10,7,15,14,5,0,6,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step181732 : Forces 14 118 17 [1,3,9,0,11,10,7,15,14,5,16,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step175216 : Forces 14 118 16 [1,3,9,0,11,10,7,15,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step181730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175217 : Forces 14 118 16 [1,3,9,0,11,10,7,0,14,5,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step164455 : Forces 14 118 15 [1,3,9,0,11,10,7,0,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step175214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175216⟩, True.intro⟩, True.intro⟩, step175217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164456 : Forces 14 118 15 [1,3,9,0,11,10,7,0,0,5,14,6,2] [] Required := by
  refine priced 4 [(1,p 0x5512107162106),(1,p 0x1544841c2108)] ?_
  decide +kernel

theorem step138703 : Forces 14 118 14 [1,3,9,0,11,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164454⟩, step164455⟩, True.intro⟩, step164456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97459 : Forces 14 118 13 [1,3,9,0,11,10,7,0,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138703
  decide +kernel

theorem step56780 : Forces 14 118 12 [1,3,9,0,11,10,7,0,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step97459
  decide +kernel

theorem step56781 : Forces 14 118 12 [1,3,9,0,0,10,7,11,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529281e58841842082102),(1666,p 0x2529162108),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step56782 : Forces 14 118 12 [1,3,9,0,0,10,7,0,11,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step56783 : Forces 14 118 12 [1,3,9,0,0,10,7,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30640 : Forces 14 118 11 [1,3,9,0,0,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56779⟩, step56780⟩, True.intro⟩, True.intro⟩, step56781⟩, step56782⟩, True.intro⟩, step56783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30641 : Forces 14 118 11 [1,3,9,0,0,0,7,10,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58a41842082102),(1666,p 0x25291a294a)] ?_
  decide +kernel

theorem step30642 : Forces 14 118 11 [1,3,9,0,0,0,7,0,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad254a41c89e68a41852082902),(1,p 0x5ad644841c7962108),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step30643 : Forces 14 118 11 [1,3,9,0,0,0,7,0,0,5,10,6,2] [] Required := by
  refine priced 10002 [(714,p 0x174c841c79e58841842082102),(715,p 0x1744841c79e58841842082102),(714,p 0x1544841c79a2108),(1428,p 0x1544841c6962108),(715,p 0x1344841c6962108)] ?_
  decide +kernel

theorem step16594 : Forces 14 118 10 [1,3,9,0,0,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30638⟩, step30639⟩, step30640⟩, True.intro⟩, step30641⟩, step30642⟩, True.intro⟩, step30643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30644 : Forces 14 118 11 [1,3,0,9,0,0,7,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30645 : Forces 14 118 11 [1,3,10,9,0,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd96b5154c841c79a2948),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step30646 : Forces 14 118 11 [1,3,0,9,10,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8daa520e4c831441882c518828c2),(371,p 0x6cd5a8daa520e44831439882c518828c2),(370,p 0x6cd5a8caa520e44831439882c518828c2),(370,p 0x16b588420318c)] ?_
  decide +kernel

theorem step56784 : Forces 14 118 12 [1,3,0,9,0,10,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56785 : Forces 14 118 12 [1,3,11,9,0,10,7,0,0,5,0,6,2] [] Required := by
  refine priced 10003 [(476,p 0x366ad45d5290712830f1ca40a51852882942),(476,p 0xd9ab51754a41c420c3c62902946),(477,p 0xd9ab51754941c420c3c62902946)] ?_
  decide +kernel

theorem step97460 : Forces 14 118 13 [1,3,0,9,11,10,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97461 : Forces 14 118 13 [1,3,12,9,11,10,7,0,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step138704 : Forces 14 118 14 [1,3,0,9,11,10,7,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138705 : Forces 14 118 14 [1,3,13,9,11,10,7,12,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step138706 : Forces 14 118 14 [1,3,0,9,11,10,7,12,13,5,0,6,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step138707 : Forces 14 118 14 [1,3,0,9,11,10,7,12,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97462 : Forces 14 118 13 [1,3,0,9,11,10,7,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138706⟩, True.intro⟩, step138707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97463 : Forces 14 118 13 [1,3,0,9,11,10,7,0,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97464 : Forces 14 118 13 [1,3,0,9,11,10,7,0,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56786 : Forces 14 118 12 [1,3,0,9,11,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97462⟩, step97463⟩, True.intro⟩, step97464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97465 : Forces 14 118 13 [1,3,0,9,0,10,7,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97466 : Forces 14 118 13 [1,3,12,9,0,10,7,11,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e3c62902946)] ?_
  decide +kernel

theorem step138708 : Forces 14 118 14 [1,3,0,9,12,10,7,11,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138709 : Forces 14 118 14 [1,3,13,9,12,10,7,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step138710 : Forces 14 118 14 [1,3,0,9,12,10,7,11,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138711 : Forces 14 118 14 [1,3,0,9,12,10,7,11,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step97467 : Forces 14 118 13 [1,3,0,9,12,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138710⟩, True.intro⟩, step138711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97468 : Forces 14 118 13 [1,3,0,9,0,10,7,11,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97469 : Forces 14 118 13 [1,3,0,9,0,10,7,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56787 : Forces 14 118 12 [1,3,0,9,0,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97466⟩, True.intro⟩, step97467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97468⟩, True.intro⟩, step97469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56788 : Forces 14 118 12 [1,3,0,9,0,10,7,0,11,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step56789 : Forces 14 118 12 [1,3,0,9,0,10,7,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30647 : Forces 14 118 11 [1,3,0,9,0,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56785⟩, True.intro⟩, step56786⟩, True.intro⟩, True.intro⟩, step56787⟩, step56788⟩, True.intro⟩, step56789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56790 : Forces 14 118 12 [1,3,0,9,0,0,7,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step56791 : Forces 14 118 12 [1,3,11,9,0,0,7,10,0,5,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e44f18a40a51852882942),(1,p 0x6cd5a8a94940949c89e3148)] ?_
  decide +kernel

theorem step97470 : Forces 14 118 13 [1,3,0,9,11,0,7,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97471 : Forces 14 118 13 [1,3,12,9,11,0,7,10,0,5,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step138712 : Forces 14 118 14 [1,3,0,9,11,12,7,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138713 : Forces 14 118 14 [1,3,13,9,11,12,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138714 : Forces 14 118 14 [1,3,0,9,11,12,7,10,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step138715 : Forces 14 118 14 [1,3,0,9,11,12,7,10,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97472 : Forces 14 118 13 [1,3,0,9,11,12,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138714⟩, True.intro⟩, step138715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97473 : Forces 14 118 13 [1,3,0,9,11,0,7,10,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97474 : Forces 14 118 13 [1,3,0,9,11,0,7,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56792 : Forces 14 118 12 [1,3,0,9,11,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97471⟩, True.intro⟩, True.intro⟩, step97472⟩, True.intro⟩, True.intro⟩, step97473⟩, True.intro⟩, step97474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97475 : Forces 14 118 13 [1,3,0,9,0,11,7,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97476 : Forces 14 118 13 [1,3,12,9,0,11,7,10,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e3c62902946)] ?_
  decide +kernel

theorem step138716 : Forces 14 118 14 [1,3,0,9,12,11,7,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138717 : Forces 14 118 14 [1,3,13,9,12,11,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138718 : Forces 14 118 14 [1,3,0,9,12,11,7,10,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138719 : Forces 14 118 14 [1,3,0,9,12,11,7,10,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step97477 : Forces 14 118 13 [1,3,0,9,12,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138718⟩, True.intro⟩, step138719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97478 : Forces 14 118 13 [1,3,0,9,0,11,7,10,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97479 : Forces 14 118 13 [1,3,0,9,0,11,7,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56793 : Forces 14 118 12 [1,3,0,9,0,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97476⟩, True.intro⟩, step97477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97478⟩, True.intro⟩, step97479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56794 : Forces 14 118 12 [1,3,0,9,0,0,7,10,11,5,0,6,2] [] Required := by
  refine priced 10000 [(769,p 0x1b356a1ab48b5a0aa2394834518828c2),(110,p 0xd9ab50b5a489e31482c518828c2),(220,p 0xd9ab50b5a489a294824418820c2)] ?_
  decide +kernel

theorem step56795 : Forces 14 118 12 [1,3,0,9,0,0,7,10,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30648 : Forces 14 118 11 [1,3,0,9,0,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56791⟩, True.intro⟩, step56792⟩, step56793⟩, True.intro⟩, True.intro⟩, step56794⟩, True.intro⟩, step56795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30649 : Forces 14 118 11 [1,3,0,9,0,0,7,0,10,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step30650 : Forces 14 118 11 [1,3,0,9,0,0,7,0,0,5,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step16595 : Forces 14 118 10 [1,3,0,9,0,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30645⟩, True.intro⟩, step30646⟩, step30647⟩, True.intro⟩, step30648⟩, step30649⟩, True.intro⟩, step30650⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
