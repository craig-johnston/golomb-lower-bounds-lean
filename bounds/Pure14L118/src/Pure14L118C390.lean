import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8332 : Forces 14 118 9 [1,3,0,0,0,0,7,0,6,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524b94839344f34518828c2),(2,p 0x366b166ca524a9283913cd24418820c2),(2,p 0xd9ac58a528990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8333 : Forces 14 118 9 [1,3,8,0,0,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(116,p 0x1b358b366a925ca41c9a678e41862083102),(175,p 0x1b358b366a925ca41c9a268a41852082902),(1221,p 0x1b358b2e5a924c941c79e58841842082102),(610,p 0x1b358b2e52924c841c79a2108),(87,p 0x6cd62c52944c841c79a2108)] ?_
  decide +kernel

theorem step17170 : Forces 14 118 10 [1,3,0,8,0,0,7,0,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17171 : Forces 14 118 10 [1,3,9,8,0,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step17172 : Forces 14 118 10 [1,3,0,8,9,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ac59b35492e520e4c831439882c518828c2),(555,p 0xd9ac59b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31327 : Forces 14 118 11 [1,3,0,8,0,9,7,0,6,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e250622394834518828c2),(2,p 0xd9ac59b29492a4a0e21061e314824418820c2),(2,p 0x6cd62c52944c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31328 : Forces 14 118 11 [1,3,10,8,0,9,7,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x6cd62cd9aa49729071283111ca40c51852882942),(62,p 0x6cd62cd96a49525071083111ca40a51852882942),(27,p 0x6cd62cd96a495250710830f18a40a51852882942),(418,p 0xd9ac59b2d492a4a0e21061e3148),(27,p 0x6cd62cd96a49325071e3148),(10,p 0x1b358b18a51321071a3148),(99,p 0x1b358b16a51321071a2948),(364,p 0x6cd62c52944c841c314a),(10,p 0x6cd62c529444841c294a),(179,p 0xd9ac588420294a)] ?_
  decide +kernel

theorem step31329 : Forces 14 118 11 [1,3,0,8,10,9,7,0,6,0,5,0,2] [] Required := by
  refine priced 200 [(5,p 0x6cd62cd9aa4992d071483094144a083c718838c2),(1,p 0x6cd62cd9aa497290712830941442083c718838c2),(10,p 0x366b166cd524b948389418420a34518828c2),(1,p 0x366b166cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step31330 : Forces 14 118 11 [1,3,0,8,0,9,7,10,6,0,5,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step31331 : Forces 14 118 11 [1,3,0,8,0,9,7,0,6,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step57590 : Forces 14 118 12 [1,3,0,8,0,9,7,0,6,0,5,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57591 : Forces 14 118 12 [1,3,11,8,0,9,7,0,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step57592 : Forces 14 118 12 [1,3,0,8,11,9,7,0,6,0,5,10,2] [] Required := by
  refine priced 10006 [(313,p 0x6cd524b9483894184a0a34618830c2),(312,p 0x6cd524b948389418420a34518828c2),(313,p 0x6cd524b928389418420a34518828c2),(625,p 0x4210)] ?_
  decide +kernel

theorem step57593 : Forces 14 118 12 [1,3,0,8,0,9,7,11,6,0,5,10,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step57594 : Forces 14 118 12 [1,3,0,8,0,9,7,0,6,11,5,10,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step31332 : Forces 14 118 11 [1,3,0,8,0,9,7,0,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step57590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57591⟩, True.intro⟩, step57592⟩, True.intro⟩, True.intro⟩, step57593⟩, True.intro⟩, step57594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17173 : Forces 14 118 10 [1,3,0,8,0,9,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step31327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31328⟩, True.intro⟩, step31329⟩, True.intro⟩, True.intro⟩, step31330⟩, True.intro⟩, step31331⟩, True.intro⟩, step31332⟩, True.intro⟩
  decide +kernel

theorem step17174 : Forces 14 118 10 [1,3,0,8,0,0,7,9,6,0,5,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step17175 : Forces 14 118 10 [1,3,0,8,0,0,7,0,6,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31333 : Forces 14 118 11 [1,3,0,8,0,0,7,0,6,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31334 : Forces 14 118 11 [1,3,10,8,0,0,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step98618 : Forces 14 118 13 [1,3,0,8,10,0,7,0,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98619 : Forces 14 118 13 [1,3,12,8,10,0,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98620 : Forces 14 118 13 [1,3,0,8,10,12,7,0,6,0,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd524b928389418420a2c518828c2),(555,p 0x6cc524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step98621 : Forces 14 118 13 [1,3,0,8,10,0,7,12,6,0,5,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step98622 : Forces 14 118 13 [1,3,0,8,10,0,7,0,6,12,5,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step57595 : Forces 14 118 12 [1,3,0,8,10,0,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98619⟩, True.intro⟩, True.intro⟩, step98620⟩, True.intro⟩, step98621⟩, True.intro⟩, step98622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31335 : Forces 14 118 11 [1,3,0,8,10,0,7,0,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57595
  decide +kernel

theorem step98623 : Forces 14 118 13 [1,3,0,8,0,10,7,0,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98624 : Forces 14 118 13 [1,3,12,8,0,10,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step139596 : Forces 14 118 14 [1,3,0,8,12,10,7,0,6,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step139597 : Forces 14 118 14 [1,3,13,8,12,10,7,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step139598 : Forces 14 118 14 [1,3,0,8,12,10,7,13,6,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step139599 : Forces 14 118 14 [1,3,0,8,12,10,7,0,6,13,5,9,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step98625 : Forces 14 118 13 [1,3,0,8,12,10,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step139596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139598⟩, True.intro⟩, step139599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139600 : Forces 14 118 14 [1,3,0,8,0,10,7,12,6,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139601 : Forces 14 118 14 [1,3,13,8,0,10,7,12,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175611 : Forces 14 118 16 [1,3,0,8,13,10,7,12,6,0,5,9,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175612 : Forces 14 118 16 [1,3,15,8,13,10,7,12,6,0,5,9,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step175613 : Forces 14 118 16 [1,3,0,8,13,10,7,12,6,15,5,9,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step164981 : Forces 14 118 15 [1,3,0,8,13,10,7,12,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step175611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139602 : Forces 14 118 14 [1,3,0,8,13,10,7,12,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step164981
  decide +kernel

theorem step139603 : Forces 14 118 14 [1,3,0,8,0,10,7,12,6,13,5,9,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step98626 : Forces 14 118 13 [1,3,0,8,0,10,7,12,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step139600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139601⟩, True.intro⟩, step139602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98627 : Forces 14 118 13 [1,3,0,8,0,10,7,0,6,12,5,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step57596 : Forces 14 118 12 [1,3,0,8,0,10,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98624⟩, True.intro⟩, step98625⟩, True.intro⟩, True.intro⟩, step98626⟩, True.intro⟩, step98627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31336 : Forces 14 118 11 [1,3,0,8,0,10,7,0,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57596
  decide +kernel

theorem step31337 : Forces 14 118 11 [1,3,0,8,0,0,7,10,6,0,5,9,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step31338 : Forces 14 118 11 [1,3,0,8,0,0,7,0,6,10,5,9,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17176 : Forces 14 118 10 [1,3,0,8,0,0,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step31333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31334⟩, True.intro⟩, step31335⟩, step31336⟩, True.intro⟩, step31337⟩, True.intro⟩, step31338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8334 : Forces 14 118 9 [1,3,0,8,0,0,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17171⟩, True.intro⟩, step17172⟩, step17173⟩, True.intro⟩, step17174⟩, True.intro⟩, step17175⟩, True.intro⟩, step17176⟩, True.intro⟩
  decide +kernel

theorem step17177 : Forces 14 118 10 [1,3,0,0,8,0,7,0,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17178 : Forces 14 118 10 [1,3,9,0,8,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 10003 [(167,p 0xd9ac59b35492e5a0e4c931478c41852082902),(1500,p 0xd9ac5972d49264a0e3c731458841842082102),(166,p 0xd9ac597294926420e3c73142108),(500,p 0xd9ac597294926420e3c63142108)] ?_
  decide +kernel

theorem step17179 : Forces 14 118 10 [1,3,0,9,8,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ac59b35492e520e4c831439882c518828c2),(555,p 0xd9ac59b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step17180 : Forces 14 118 10 [1,3,0,0,8,9,7,0,6,0,5,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b35492e4a0e250612828f34518828c2),(1,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step17181 : Forces 14 118 10 [1,3,0,0,8,0,7,9,6,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ac59b354916a40a51c990628f2c518828c2),(834,p 0xd9ac58a52878c628b1c318818c2)] ?_
  decide +kernel

theorem step17182 : Forces 14 118 10 [1,3,0,0,8,0,7,0,6,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31339 : Forces 14 118 11 [1,3,0,0,8,0,7,0,6,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31340 : Forces 14 118 11 [1,3,10,0,8,0,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step98628 : Forces 14 118 13 [1,3,0,10,8,0,7,0,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98629 : Forces 14 118 13 [1,3,12,10,8,0,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98630 : Forces 14 118 13 [1,3,0,10,8,12,7,0,6,0,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd524b928389418420a2c518828c2),(555,p 0x6cc524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step98631 : Forces 14 118 13 [1,3,0,10,8,0,7,12,6,0,5,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step98632 : Forces 14 118 13 [1,3,0,10,8,0,7,0,6,12,5,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step57597 : Forces 14 118 12 [1,3,0,10,8,0,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98629⟩, True.intro⟩, True.intro⟩, step98630⟩, True.intro⟩, step98631⟩, True.intro⟩, step98632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31341 : Forces 14 118 11 [1,3,0,10,8,0,7,0,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57597
  decide +kernel

theorem step98633 : Forces 14 118 13 [1,3,0,0,8,10,7,0,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98634 : Forces 14 118 13 [1,3,12,0,8,10,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98635 : Forces 14 118 13 [1,3,0,12,8,10,7,0,6,0,5,9,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step98636 : Forces 14 118 13 [1,3,0,0,8,10,7,12,6,0,5,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step98637 : Forces 14 118 13 [1,3,0,0,8,10,7,0,6,12,5,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step57598 : Forces 14 118 12 [1,3,0,0,8,10,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98634⟩, step98635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98636⟩, True.intro⟩, step98637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31342 : Forces 14 118 11 [1,3,0,0,8,10,7,0,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57598
  decide +kernel

theorem step31343 : Forces 14 118 11 [1,3,0,0,8,0,7,10,6,0,5,9,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step31344 : Forces 14 118 11 [1,3,0,0,8,0,7,0,6,10,5,9,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17183 : Forces 14 118 10 [1,3,0,0,8,0,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step31339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31340⟩, step31341⟩, True.intro⟩, step31342⟩, True.intro⟩, step31343⟩, True.intro⟩, step31344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8335 : Forces 14 118 9 [1,3,0,0,8,0,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17178⟩, step17179⟩, True.intro⟩, step17180⟩, True.intro⟩, step17181⟩, True.intro⟩, step17182⟩, True.intro⟩, step17183⟩, True.intro⟩
  decide +kernel

theorem step17184 : Forces 14 118 10 [1,3,0,0,0,8,7,0,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17185 : Forces 14 118 10 [1,3,9,0,0,8,7,0,6,0,5,0,2] [] Required := by
  refine priced 10004 [(330,p 0xd9ac59b35492e520e25062678c41862083102),(165,p 0xd9ac59b2d49264a0e21061e58841842082102),(824,p 0xd9ac5972d49264a0e21061e58841842082102),(659,p 0x1b358b2e529225081a2108),(110,p 0x6cd62c52942108162108)] ?_
  decide +kernel

theorem step17186 : Forces 14 118 10 [1,3,0,9,0,8,7,0,6,0,5,0,2] [] Required := by
  refine priced 6 [(1,p 0xd9ac59b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step31345 : Forces 14 118 11 [1,3,0,0,9,8,7,0,6,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e250610828f34518828c2),(2,p 0x6cd62cd94a495250710830d24418820c2),(2,p 0xd9ac58a52899083891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31346 : Forces 14 118 11 [1,3,10,0,9,8,7,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(645,p 0x6cd62cd9aa497290712830941478e41862083102),(968,p 0x1b358b2e52924c841c2108),(484,p 0x6b18)] ?_
  decide +kernel

theorem step31347 : Forces 14 118 11 [1,3,0,10,9,8,7,0,6,0,5,0,2] [] Required := by
  refine priced 200 [(5,p 0x6cd62cd9aa4992d071483094144a083c718838c2),(1,p 0x6cd62cd9aa497290712830941442083c718838c2),(10,p 0x366b166cd524b948389418420a34518828c2),(1,p 0x366b166cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step31348 : Forces 14 118 11 [1,3,0,0,9,8,7,10,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step31349 : Forces 14 118 11 [1,3,0,0,9,8,7,0,6,10,5,0,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step31350 : Forces 14 118 11 [1,3,0,0,9,8,7,0,6,0,5,10,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step17187 : Forces 14 118 10 [1,3,0,0,9,8,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step31345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31346⟩, step31347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31348⟩, True.intro⟩, step31349⟩, True.intro⟩, step31350⟩, True.intro⟩
  decide +kernel

theorem step17188 : Forces 14 118 10 [1,3,0,0,0,8,7,9,6,0,5,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step17189 : Forces 14 118 10 [1,3,0,0,0,8,7,0,6,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step31351 : Forces 14 118 11 [1,3,0,0,0,8,7,0,6,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step31352 : Forces 14 118 11 [1,3,10,0,0,8,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step98638 : Forces 14 118 13 [1,3,0,10,0,8,7,0,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98639 : Forces 14 118 13 [1,3,12,10,0,8,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step139604 : Forces 14 118 14 [1,3,0,10,12,8,7,0,6,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step139605 : Forces 14 118 14 [1,3,13,10,12,8,7,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step139606 : Forces 14 118 14 [1,3,0,10,12,8,7,13,6,0,5,9,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step139607 : Forces 14 118 14 [1,3,0,10,12,8,7,0,6,13,5,9,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step98640 : Forces 14 118 13 [1,3,0,10,12,8,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step139604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139606⟩, True.intro⟩, step139607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139608 : Forces 14 118 14 [1,3,0,10,0,8,7,12,6,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139609 : Forces 14 118 14 [1,3,13,10,0,8,7,12,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step185403 : Forces 14 118 18 [1,3,0,10,13,8,7,12,6,0,5,9,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185404 : Forces 14 118 18 [1,3,17,10,13,8,7,12,6,0,5,9,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step185405 : Forces 14 118 18 [1,3,0,10,13,8,7,12,6,17,5,9,2] [] Required := by
  refine collision 5 9 9 13 33 ?_
  decide +kernel

theorem step181926 : Forces 14 118 17 [1,3,0,10,13,8,7,12,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step185403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175614 : Forces 14 118 16 [1,3,0,10,13,8,7,12,6,0,5,9,2] [] Required := by
  refine advance 10 13 ?_ step181926
  decide +kernel

theorem step164982 : Forces 14 118 15 [1,3,0,10,13,8,7,12,6,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step175614
  decide +kernel

theorem step139610 : Forces 14 118 14 [1,3,0,10,13,8,7,12,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step164982
  decide +kernel

theorem step139611 : Forces 14 118 14 [1,3,0,10,0,8,7,12,6,13,5,9,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step98641 : Forces 14 118 13 [1,3,0,10,0,8,7,12,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step139608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139609⟩, True.intro⟩, step139610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98642 : Forces 14 118 13 [1,3,0,10,0,8,7,0,6,12,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57599 : Forces 14 118 12 [1,3,0,10,0,8,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98639⟩, True.intro⟩, step98640⟩, True.intro⟩, True.intro⟩, step98641⟩, True.intro⟩, step98642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31353 : Forces 14 118 11 [1,3,0,10,0,8,7,0,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57599
  decide +kernel

theorem step98643 : Forces 14 118 13 [1,3,0,0,10,8,7,0,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98644 : Forces 14 118 13 [1,3,12,0,10,8,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step139612 : Forces 14 118 14 [1,3,0,12,10,8,7,0,6,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step139613 : Forces 14 118 14 [1,3,13,12,10,8,7,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step185406 : Forces 14 118 18 [1,3,0,12,10,8,7,13,6,0,5,9,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185407 : Forces 14 118 18 [1,3,17,12,10,8,7,13,6,0,5,9,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step185408 : Forces 14 118 18 [1,3,0,12,10,8,7,13,6,17,5,9,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step181927 : Forces 14 118 17 [1,3,0,12,10,8,7,13,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step185406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175615 : Forces 14 118 16 [1,3,0,12,10,8,7,13,6,0,5,9,2] [] Required := by
  refine advance 10 13 ?_ step181927
  decide +kernel

theorem step164983 : Forces 14 118 15 [1,3,0,12,10,8,7,13,6,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step175615
  decide +kernel

theorem step139614 : Forces 14 118 14 [1,3,0,12,10,8,7,13,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step164983
  decide +kernel

theorem step139615 : Forces 14 118 14 [1,3,0,12,10,8,7,0,6,13,5,9,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98645 : Forces 14 118 13 [1,3,0,12,10,8,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step139612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139614⟩, True.intro⟩, step139615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98646 : Forces 14 118 13 [1,3,0,0,10,8,7,12,6,0,5,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step98647 : Forces 14 118 13 [1,3,0,0,10,8,7,0,6,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step57600 : Forces 14 118 12 [1,3,0,0,10,8,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98644⟩, step98645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98646⟩, True.intro⟩, step98647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31354 : Forces 14 118 11 [1,3,0,0,10,8,7,0,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57600
  decide +kernel

theorem step31355 : Forces 14 118 11 [1,3,0,0,0,8,7,10,6,0,5,9,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step31356 : Forces 14 118 11 [1,3,0,0,0,8,7,0,6,10,5,9,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17190 : Forces 14 118 10 [1,3,0,0,0,8,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step31351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31352⟩, step31353⟩, step31354⟩, True.intro⟩, True.intro⟩, step31355⟩, True.intro⟩, step31356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8336 : Forces 14 118 9 [1,3,0,0,0,8,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17185⟩, step17186⟩, step17187⟩, True.intro⟩, True.intro⟩, step17188⟩, True.intro⟩, step17189⟩, True.intro⟩, step17190⟩, True.intro⟩
  decide +kernel

theorem step8337 : Forces 14 118 9 [1,3,0,0,0,0,7,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(486,p 0x1b358b366a922d4816a3934d12c518828c2),(278,p 0x1b358b366a922d4814a39344f2c518828c2),(69,p 0x6cd62cb94a4913cb24418820c2),(209,p 0x1b358b14a50f2cb1c318818c2),(694,p 0x1b358b14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step8338 : Forces 14 118 9 [1,3,0,0,0,0,7,0,6,8,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624b94839344f34518828c2),(2,p 0xd9ac58d628a9283913cd24418820c2),(2,p 0x6cd62c990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17191 : Forces 14 118 10 [1,3,0,0,0,0,7,0,6,0,5,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step17192 : Forces 14 118 10 [1,3,9,0,0,0,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step57601 : Forces 14 118 12 [1,3,0,9,0,0,7,0,6,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57602 : Forces 14 118 12 [1,3,11,9,0,0,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98648 : Forces 14 118 13 [1,3,0,9,11,0,7,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98649 : Forces 14 118 13 [1,3,12,9,11,0,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164984 : Forces 14 118 15 [1,3,0,9,11,12,7,0,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164985 : Forces 14 118 15 [1,3,14,9,11,12,7,0,6,0,5,8,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step164986 : Forces 14 118 15 [1,3,0,9,11,12,7,14,6,0,5,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step164987 : Forces 14 118 15 [1,3,0,9,11,12,7,0,6,14,5,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step139616 : Forces 14 118 14 [1,3,0,9,11,12,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164986⟩, True.intro⟩, step164987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98650 : Forces 14 118 13 [1,3,0,9,11,12,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139616
  decide +kernel

theorem step164988 : Forces 14 118 15 [1,3,0,9,11,0,7,12,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164989 : Forces 14 118 15 [1,3,14,9,11,0,7,12,6,0,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step164990 : Forces 14 118 15 [1,3,0,9,11,14,7,12,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step164991 : Forces 14 118 15 [1,3,0,9,11,0,7,12,6,14,5,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step139617 : Forces 14 118 14 [1,3,0,9,11,0,7,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164989⟩, True.intro⟩, True.intro⟩, step164990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98651 : Forces 14 118 13 [1,3,0,9,11,0,7,12,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139617
  decide +kernel

theorem step98652 : Forces 14 118 13 [1,3,0,9,11,0,7,0,6,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57603 : Forces 14 118 12 [1,3,0,9,11,0,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98649⟩, True.intro⟩, True.intro⟩, step98650⟩, True.intro⟩, step98651⟩, True.intro⟩, step98652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98653 : Forces 14 118 13 [1,3,0,9,0,11,7,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98654 : Forces 14 118 13 [1,3,12,9,0,11,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164992 : Forces 14 118 15 [1,3,0,9,12,11,7,0,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164993 : Forces 14 118 15 [1,3,14,9,12,11,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step164994 : Forces 14 118 15 [1,3,0,9,12,11,7,14,6,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step164995 : Forces 14 118 15 [1,3,0,9,12,11,7,0,6,14,5,8,2] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step139618 : Forces 14 118 14 [1,3,0,9,12,11,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164994⟩, True.intro⟩, step164995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98655 : Forces 14 118 13 [1,3,0,9,12,11,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139618
  decide +kernel

theorem step98656 : Forces 14 118 13 [1,3,0,9,0,11,7,12,6,0,5,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step98657 : Forces 14 118 13 [1,3,0,9,0,11,7,0,6,12,5,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step57604 : Forces 14 118 12 [1,3,0,9,0,11,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98654⟩, True.intro⟩, step98655⟩, True.intro⟩, True.intro⟩, step98656⟩, True.intro⟩, step98657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98658 : Forces 14 118 13 [1,3,0,9,0,0,7,11,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step98659 : Forces 14 118 13 [1,3,12,9,0,0,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164996 : Forces 14 118 15 [1,3,0,9,12,0,7,11,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164997 : Forces 14 118 15 [1,3,14,9,12,0,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step164998 : Forces 14 118 15 [1,3,0,9,12,14,7,11,6,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step164999 : Forces 14 118 15 [1,3,0,9,12,0,7,11,6,14,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step139619 : Forces 14 118 14 [1,3,0,9,12,0,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164997⟩, True.intro⟩, True.intro⟩, step164998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98660 : Forces 14 118 13 [1,3,0,9,12,0,7,11,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139619
  decide +kernel

theorem step165000 : Forces 14 118 15 [1,3,0,9,0,12,7,11,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165001 : Forces 14 118 15 [1,3,14,9,0,12,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181928 : Forces 14 118 17 [1,3,0,9,14,12,7,11,6,0,5,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181929 : Forces 14 118 17 [1,3,16,9,14,12,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step181930 : Forces 14 118 17 [1,3,0,9,14,12,7,11,6,16,5,8,2] [] Required := by
  refine collision 3 6 8 12 35 ?_
  decide +kernel

theorem step175616 : Forces 14 118 16 [1,3,0,9,14,12,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step181928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165002 : Forces 14 118 15 [1,3,0,9,14,12,7,11,6,0,5,8,2] [] Required := by
  refine advance 10 13 ?_ step175616
  decide +kernel

theorem step165003 : Forces 14 118 15 [1,3,0,9,0,12,7,11,6,14,5,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step139620 : Forces 14 118 14 [1,3,0,9,0,12,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step165000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165001⟩, True.intro⟩, step165002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98661 : Forces 14 118 13 [1,3,0,9,0,12,7,11,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139620
  decide +kernel

theorem step98662 : Forces 14 118 13 [1,3,0,9,0,0,7,11,6,12,5,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57605 : Forces 14 118 12 [1,3,0,9,0,0,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98659⟩, True.intro⟩, step98660⟩, step98661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57606 : Forces 14 118 12 [1,3,0,9,0,0,7,0,6,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31357 : Forces 14 118 11 [1,3,0,9,0,0,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step57601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57602⟩, True.intro⟩, step57603⟩, step57604⟩, True.intro⟩, step57605⟩, True.intro⟩, step57606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17193 : Forces 14 118 10 [1,3,0,9,0,0,7,0,6,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31357
  decide +kernel

theorem step57607 : Forces 14 118 12 [1,3,0,0,9,0,7,0,6,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57608 : Forces 14 118 12 [1,3,11,0,9,0,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98663 : Forces 14 118 13 [1,3,0,11,9,0,7,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98664 : Forces 14 118 13 [1,3,12,11,9,0,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165004 : Forces 14 118 15 [1,3,0,11,9,12,7,0,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165005 : Forces 14 118 15 [1,3,14,11,9,12,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step165006 : Forces 14 118 15 [1,3,0,11,9,12,7,14,6,0,5,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165007 : Forces 14 118 15 [1,3,0,11,9,12,7,0,6,14,5,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step139621 : Forces 14 118 14 [1,3,0,11,9,12,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step165004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165006⟩, True.intro⟩, step165007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98665 : Forces 14 118 13 [1,3,0,11,9,12,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139621
  decide +kernel

theorem step165008 : Forces 14 118 15 [1,3,0,11,9,0,7,12,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165009 : Forces 14 118 15 [1,3,14,11,9,0,7,12,6,0,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step181931 : Forces 14 118 17 [1,3,0,11,9,14,7,12,6,0,5,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181932 : Forces 14 118 17 [1,3,16,11,9,14,7,12,6,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181933 : Forces 14 118 17 [1,3,0,11,9,14,7,12,6,16,5,8,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step175617 : Forces 14 118 16 [1,3,0,11,9,14,7,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step181931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165010 : Forces 14 118 15 [1,3,0,11,9,14,7,12,6,0,5,8,2] [] Required := by
  refine advance 10 13 ?_ step175617
  decide +kernel

theorem step165011 : Forces 14 118 15 [1,3,0,11,9,0,7,12,6,14,5,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step139622 : Forces 14 118 14 [1,3,0,11,9,0,7,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step165008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165009⟩, True.intro⟩, True.intro⟩, step165010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98666 : Forces 14 118 13 [1,3,0,11,9,0,7,12,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139622
  decide +kernel

theorem step98667 : Forces 14 118 13 [1,3,0,11,9,0,7,0,6,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57609 : Forces 14 118 12 [1,3,0,11,9,0,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98664⟩, True.intro⟩, True.intro⟩, step98665⟩, True.intro⟩, step98666⟩, True.intro⟩, step98667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98668 : Forces 14 118 13 [1,3,0,0,9,11,7,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98669 : Forces 14 118 13 [1,3,12,0,9,11,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165012 : Forces 14 118 15 [1,3,0,12,9,11,7,0,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165013 : Forces 14 118 15 [1,3,14,12,9,11,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step165014 : Forces 14 118 15 [1,3,0,12,9,11,7,14,6,0,5,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step165015 : Forces 14 118 15 [1,3,0,12,9,11,7,0,6,14,5,8,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step139623 : Forces 14 118 14 [1,3,0,12,9,11,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step165012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165014⟩, True.intro⟩, step165015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98670 : Forces 14 118 13 [1,3,0,12,9,11,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139623
  decide +kernel

theorem step98671 : Forces 14 118 13 [1,3,0,0,9,11,7,12,6,0,5,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step98672 : Forces 14 118 13 [1,3,0,0,9,11,7,0,6,12,5,8,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step57610 : Forces 14 118 12 [1,3,0,0,9,11,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98669⟩, step98670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98671⟩, True.intro⟩, step98672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98673 : Forces 14 118 13 [1,3,0,0,9,0,7,11,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step98674 : Forces 14 118 13 [1,3,12,0,9,0,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165016 : Forces 14 118 15 [1,3,0,12,9,0,7,11,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165017 : Forces 14 118 15 [1,3,14,12,9,0,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step165018 : Forces 14 118 15 [1,3,0,12,9,14,7,11,6,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step165019 : Forces 14 118 15 [1,3,0,12,9,0,7,11,6,14,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step139624 : Forces 14 118 14 [1,3,0,12,9,0,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step165016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165017⟩, True.intro⟩, True.intro⟩, step165018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98675 : Forces 14 118 13 [1,3,0,12,9,0,7,11,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139624
  decide +kernel

theorem step98676 : Forces 14 118 13 [1,3,0,0,9,12,7,11,6,0,5,8,2] [] Required := by
  refine priced 10000 [(3333,p 0xb94a48b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step98677 : Forces 14 118 13 [1,3,0,0,9,0,7,11,6,12,5,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57611 : Forces 14 118 12 [1,3,0,0,9,0,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98674⟩, step98675⟩, True.intro⟩, step98676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57612 : Forces 14 118 12 [1,3,0,0,9,0,7,0,6,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31358 : Forces 14 118 11 [1,3,0,0,9,0,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step57607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57608⟩, step57609⟩, True.intro⟩, step57610⟩, True.intro⟩, step57611⟩, True.intro⟩, step57612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17194 : Forces 14 118 10 [1,3,0,0,9,0,7,0,6,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31358
  decide +kernel

theorem step57613 : Forces 14 118 12 [1,3,0,0,0,9,7,0,6,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step57614 : Forces 14 118 12 [1,3,11,0,0,9,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98678 : Forces 14 118 13 [1,3,0,11,0,9,7,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98679 : Forces 14 118 13 [1,3,12,11,0,9,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165020 : Forces 14 118 15 [1,3,0,11,12,9,7,0,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165021 : Forces 14 118 15 [1,3,14,11,12,9,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step165022 : Forces 14 118 15 [1,3,0,11,12,9,7,14,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step165023 : Forces 14 118 15 [1,3,0,11,12,9,7,0,6,14,5,8,2] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step139625 : Forces 14 118 14 [1,3,0,11,12,9,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step165020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165022⟩, True.intro⟩, step165023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98680 : Forces 14 118 13 [1,3,0,11,12,9,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139625
  decide +kernel

theorem step165024 : Forces 14 118 15 [1,3,0,11,0,9,7,12,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165025 : Forces 14 118 15 [1,3,14,11,0,9,7,12,6,0,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step165026 : Forces 14 118 15 [1,3,0,11,14,9,7,12,6,0,5,8,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step165027 : Forces 14 118 15 [1,3,0,11,0,9,7,12,6,14,5,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step139626 : Forces 14 118 14 [1,3,0,11,0,9,7,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step165024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165025⟩, True.intro⟩, step165026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98681 : Forces 14 118 13 [1,3,0,11,0,9,7,12,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139626
  decide +kernel

theorem step98682 : Forces 14 118 13 [1,3,0,11,0,9,7,0,6,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57615 : Forces 14 118 12 [1,3,0,11,0,9,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98679⟩, True.intro⟩, step98680⟩, True.intro⟩, True.intro⟩, step98681⟩, True.intro⟩, step98682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98683 : Forces 14 118 13 [1,3,0,0,11,9,7,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98684 : Forces 14 118 13 [1,3,12,0,11,9,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165028 : Forces 14 118 15 [1,3,0,12,11,9,7,0,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165029 : Forces 14 118 15 [1,3,14,12,11,9,7,0,6,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step165030 : Forces 14 118 15 [1,3,0,12,11,9,7,14,6,0,5,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step165031 : Forces 14 118 15 [1,3,0,12,11,9,7,0,6,14,5,8,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step139627 : Forces 14 118 14 [1,3,0,12,11,9,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step165028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165030⟩, True.intro⟩, step165031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98685 : Forces 14 118 13 [1,3,0,12,11,9,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139627
  decide +kernel

theorem step98686 : Forces 14 118 13 [1,3,0,0,11,9,7,12,6,0,5,8,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step98687 : Forces 14 118 13 [1,3,0,0,11,9,7,0,6,12,5,8,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step57616 : Forces 14 118 12 [1,3,0,0,11,9,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98684⟩, step98685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98686⟩, True.intro⟩, step98687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57617 : Forces 14 118 12 [1,3,0,0,0,9,7,11,6,0,5,8,2] [] Required := by
  refine priced 10000 [(476,p 0xd9aa48b520528e44f24418820c2),(476,p 0x6cb52452903cd24418820c2),(477,p 0x2e529234b1c318818c2),(2857,p 0x59218c6)] ?_
  decide +kernel

theorem step57618 : Forces 14 118 12 [1,3,0,0,0,9,7,0,6,11,5,8,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step31359 : Forces 14 118 11 [1,3,0,0,0,9,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step57613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57614⟩, step57615⟩, step57616⟩, True.intro⟩, True.intro⟩, step57617⟩, True.intro⟩, step57618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17195 : Forces 14 118 10 [1,3,0,0,0,9,7,0,6,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31359
  decide +kernel

theorem step17196 : Forces 14 118 10 [1,3,0,0,0,0,7,9,6,0,5,8,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step17197 : Forces 14 118 10 [1,3,0,0,0,0,7,0,6,9,5,8,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step8339 : Forces 14 118 9 [1,3,0,0,0,0,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step17191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17192⟩, step17193⟩, step17194⟩, step17195⟩, True.intro⟩, step17196⟩, True.intro⟩, step17197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3458 : Forces 14 118 8 [1,3,0,0,0,0,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step8332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8333⟩, step8334⟩, step8335⟩, step8336⟩, True.intro⟩, step8337⟩, True.intro⟩, step8338⟩, True.intro⟩, step8339⟩, True.intro⟩
  decide +kernel

end Pure14L118
