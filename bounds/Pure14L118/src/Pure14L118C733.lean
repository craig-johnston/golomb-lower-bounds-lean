import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10476 : Forces 14 118 9 [1,4,0,0,0,0,7,0,6,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524b94839344f34518828c2),(2,p 0x366b166ca524a9283913cd24418820c2),(2,p 0xd9ac58a528990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10477 : Forces 14 118 9 [1,4,8,0,0,0,7,0,6,0,3,0,2] [] Required := by
  refine priced 5 [(1,p 0x1b358b325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step19757 : Forces 14 118 10 [1,4,0,8,0,0,7,0,6,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19758 : Forces 14 118 10 [1,4,9,8,0,0,7,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step19759 : Forces 14 118 10 [1,4,0,8,9,0,7,0,6,0,3,0,2] [] Required := by
  refine priced 9998 [(690,p 0xd9ac59b35492e520e4c8314398834518828c2),(344,p 0xd9ac59b2d492a4a0e4c831439882c518828c2),(345,p 0xc6304210)] ?_
  decide +kernel

theorem step19760 : Forces 14 118 10 [1,4,0,8,0,9,7,0,6,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35492e520e250622394834518828c2),(454,p 0xd9ac59b2d49264a0e25061e394824418820c2),(455,p 0xd9ac5992d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step19761 : Forces 14 118 10 [1,4,0,8,0,0,7,9,6,0,3,0,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ac59b354916a40a51c9a239482c518828c2),(666,p 0x366b165cb52489e314824418820c2)] ?_
  decide +kernel

theorem step19762 : Forces 14 118 10 [1,4,0,8,0,0,7,0,6,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step37073 : Forces 14 118 11 [1,4,0,8,0,0,7,0,6,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37074 : Forces 14 118 11 [1,4,10,8,0,0,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37075 : Forces 14 118 11 [1,4,0,8,10,0,7,0,6,0,3,9,2] [] Required := by
  refine priced 9999 [(833,p 0x1b35492e4a0e4c831439882c518828c2),(278,p 0x1b2d49264a0e44731439882c518828c2),(556,p 0x8420318c),(555,p 0x4210)] ?_
  decide +kernel

theorem step37076 : Forces 14 118 11 [1,4,0,8,0,10,7,0,6,0,3,9,2] [] Required := by
  refine priced 10002 [(357,p 0x1b35492e4a0e25062239482c518828c2),(357,p 0x1b2d49264a0e25061e39482c418820c2),(715,p 0x1b2d49264a0e25061e314824418820c2),(357,p 0x8420294a)] ?_
  decide +kernel

theorem step37077 : Forces 14 118 11 [1,4,0,8,0,0,7,10,6,0,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a239482c518828c2),(513,p 0x5ca52489a294824418820c2),(769,p 0x1a294a),(257,p 0x318c)] ?_
  decide +kernel

theorem step37078 : Forces 14 118 11 [1,4,0,8,0,0,7,0,6,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step19763 : Forces 14 118 10 [1,4,0,8,0,0,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step37073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37074⟩, True.intro⟩, step37075⟩, step37076⟩, True.intro⟩, step37077⟩, True.intro⟩, step37078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10478 : Forces 14 118 9 [1,4,0,8,0,0,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step19757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19758⟩, True.intro⟩, step19759⟩, step19760⟩, True.intro⟩, step19761⟩, True.intro⟩, step19762⟩, True.intro⟩, step19763⟩, True.intro⟩
  decide +kernel

theorem step19764 : Forces 14 118 10 [1,4,0,0,8,0,7,0,6,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19765 : Forces 14 118 10 [1,4,9,0,8,0,7,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(156,p 0xd9ac59b35492e520e4c831478c41852082902),(469,p 0xd9ac59b35492e4a0e4c831468a41852082902),(469,p 0xd9ac5972d49264a0e3c731458841842082102),(468,p 0x366b165ca524990838f1cc5162106),(313,p 0x366b16294a26420e3c63142108)] ?_
  decide +kernel

theorem step19766 : Forces 14 118 10 [1,4,0,9,8,0,7,0,6,0,3,0,2] [] Required := by
  refine priced 9998 [(690,p 0xd9ac59b35492e520e4c8314398834518828c2),(344,p 0xd9ac59b2d492a4a0e4c831439882c518828c2),(345,p 0xc6304210)] ?_
  decide +kernel

theorem step19767 : Forces 14 118 10 [1,4,0,0,8,9,7,0,6,0,3,0,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ac59b35492e4a0e250612828f34518828c2),(385,p 0x366b165cb524990838b1c318818c2),(384,p 0xd9ac58b528990838b1c318818c2)] ?_
  decide +kernel

theorem step19768 : Forces 14 118 10 [1,4,0,0,8,0,7,9,6,0,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0xd9ac59b354916a40b51c992628f2c518828c2),(715,p 0xd9ac58b52878c628b24318818c2),(178,p 0x6cd62c78c628b1c318818c2),(179,p 0x366b1618c61618c6)] ?_
  decide +kernel

theorem step19769 : Forces 14 118 10 [1,4,0,0,8,0,7,0,6,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step37079 : Forces 14 118 11 [1,4,0,0,8,0,7,0,6,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step37080 : Forces 14 118 11 [1,4,10,0,8,0,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37081 : Forces 14 118 11 [1,4,0,10,8,0,7,0,6,0,3,9,2] [] Required := by
  refine priced 9999 [(833,p 0x1b35492e4a0e4c831439882c518828c2),(278,p 0x1b2d49264a0e44731439882c518828c2),(556,p 0x8420318c),(555,p 0x4210)] ?_
  decide +kernel

theorem step37082 : Forces 14 118 11 [1,4,0,0,8,10,7,0,6,0,3,9,2] [] Required := by
  refine priced 10000 [(278,p 0x1b35492e4a0e250612828f2c518828c2),(555,p 0x1b35492a4a0e250610828f2c518828c2),(278,p 0x5ca524992838b1c318818c2),(278,p 0x5ca524990838b1c318818c2),(278,p 0xb528990838b1c318818c2)] ?_
  decide +kernel

theorem step37083 : Forces 14 118 11 [1,4,0,0,8,0,7,10,6,0,3,9,2] [] Required := by
  refine priced 25 [(2,p 0x1b354916a40a51c990628f2c518828c2),(1,p 0xb52878e628b24318818c2),(1,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step37084 : Forces 14 118 11 [1,4,0,0,8,0,7,0,6,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19770 : Forces 14 118 10 [1,4,0,0,8,0,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step37079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37080⟩, step37081⟩, True.intro⟩, step37082⟩, True.intro⟩, step37083⟩, True.intro⟩, step37084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10479 : Forces 14 118 9 [1,4,0,0,8,0,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step19764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19765⟩, step19766⟩, True.intro⟩, step19767⟩, True.intro⟩, step19768⟩, True.intro⟩, step19769⟩, True.intro⟩, step19770⟩, True.intro⟩
  decide +kernel

theorem step19771 : Forces 14 118 10 [1,4,0,0,0,8,7,0,6,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19772 : Forces 14 118 10 [1,4,9,0,0,8,7,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(135,p 0xd9ac59b35492e520e25062678e41862083102),(269,p 0xd9ac59b35492e520e25062278c41852082902),(134,p 0xd9ac59b35492e4a0e25062278c41852082902),(23,p 0xd9ac59b2d49264a0e21061e68a41842082102),(582,p 0xd9ac59b2d49264a0e21061e58841842082102),(23,p 0xd9ac5972d49264a0e21061e58841842082102),(493,p 0x1b358b14a51321071a2108)] ?_
  decide +kernel

theorem step19773 : Forces 14 118 10 [1,4,0,9,0,8,7,0,6,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35492e520e250622394834518828c2),(454,p 0xd9ac59b2d49264a0e25061e394824418820c2),(455,p 0xd9ac5992d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step19774 : Forces 14 118 10 [1,4,0,0,9,8,7,0,6,0,3,0,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ac59b35492e4a0e250612828f34518828c2),(385,p 0x366b165cb524990838b1c318818c2),(384,p 0xd9ac58b528990838b1c318818c2)] ?_
  decide +kernel

theorem step19775 : Forces 14 118 10 [1,4,0,0,0,8,7,9,6,0,3,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step19776 : Forces 14 118 10 [1,4,0,0,0,8,7,0,6,9,3,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step37085 : Forces 14 118 11 [1,4,0,0,0,8,7,0,6,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step37086 : Forces 14 118 11 [1,4,10,0,0,8,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37087 : Forces 14 118 11 [1,4,0,10,0,8,7,0,6,0,3,9,2] [] Required := by
  refine priced 10002 [(357,p 0x1b35492e4a0e25062239482c518828c2),(357,p 0x1b2d49264a0e25061e39482c418820c2),(715,p 0x1b2d49264a0e25061e314824418820c2),(357,p 0x8420294a)] ?_
  decide +kernel

theorem step151880 : Forces 14 118 14 [1,4,0,0,10,8,7,0,6,0,3,9,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step151881 : Forces 14 118 14 [1,4,13,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step183602 : Forces 14 118 17 [1,4,0,13,10,8,7,0,6,0,3,9,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step183603 : Forces 14 118 17 [1,4,16,13,10,8,7,0,6,0,3,9,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a)] ?_
  decide +kernel

theorem step183604 : Forces 14 118 17 [1,4,0,13,10,8,7,16,6,0,3,9,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step183605 : Forces 14 118 17 [1,4,0,13,10,8,7,0,6,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step178138 : Forces 14 118 16 [1,4,0,13,10,8,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step183602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183604⟩, True.intro⟩, step183605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169112 : Forces 14 118 15 [1,4,0,13,10,8,7,0,6,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step178138
  decide +kernel

theorem step151882 : Forces 14 118 14 [1,4,0,13,10,8,7,0,6,0,3,9,2] [] Required := by
  refine advance 10 13 ?_ step169112
  decide +kernel

theorem step151883 : Forces 14 118 14 [1,4,0,0,10,8,7,13,6,0,3,9,2] [] Required := by
  refine priced 9 [(2,p 0xb96a48b1c318818c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step151884 : Forces 14 118 14 [1,4,0,0,10,8,7,0,6,13,3,9,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step116442 : Forces 14 118 13 [1,4,0,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step151880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151881⟩, step151882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151883⟩, True.intro⟩, step151884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70003 : Forces 14 118 12 [1,4,0,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step116442
  decide +kernel

theorem step37088 : Forces 14 118 11 [1,4,0,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine advance 11 13 ?_ step70003
  decide +kernel

theorem step37089 : Forces 14 118 11 [1,4,0,0,0,8,7,10,6,0,3,9,2] [] Required := by
  refine priced 10003 [(263,p 0x6cd52452904cf2c418820c2),(790,p 0x6cd52452903cf2c418820c2),(526,p 0x52943491c318818c2),(1053,p 0x59218c6)] ?_
  decide +kernel

theorem step37090 : Forces 14 118 11 [1,4,0,0,0,8,7,0,6,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step19777 : Forces 14 118 10 [1,4,0,0,0,8,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step37085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37086⟩, step37087⟩, step37088⟩, True.intro⟩, True.intro⟩, step37089⟩, True.intro⟩, step37090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10480 : Forces 14 118 9 [1,4,0,0,0,8,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step19771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19772⟩, step19773⟩, step19774⟩, True.intro⟩, True.intro⟩, step19775⟩, True.intro⟩, step19776⟩, True.intro⟩, step19777⟩, True.intro⟩
  decide +kernel

theorem step10481 : Forces 14 118 9 [1,4,0,0,0,0,7,8,6,0,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x1b358b366a9235481aa3954d33c618830c2),(119,p 0x1b358b366a92354816a3934d134518828c2),(178,p 0x1b358b366a922d4814a39344f34518828c2),(119,p 0x1b358b366a922d4814a39344f2c518828c2),(119,p 0x6cd62cb94a49134b24318818c2),(298,p 0x6cd62cb94a4912cb24318818c2),(119,p 0x1b358b16a50f2cb1c318818c2),(536,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step10482 : Forces 14 118 9 [1,4,0,0,0,0,7,0,6,8,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624b94839344f34518828c2),(2,p 0xd9ac58d628a9283913cd24418820c2),(2,p 0x6cd62c990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19778 : Forces 14 118 10 [1,4,0,0,0,0,7,0,6,0,3,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step19779 : Forces 14 118 10 [1,4,9,0,0,0,7,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step19780 : Forces 14 118 10 [1,4,0,9,0,0,7,0,6,0,3,8,2] [] Required := by
  refine priced 16 [(1,p 0x366a925c941c99e39482c518828c2),(1,p 0x365a924c941c89e294824418820c2),(1,p 0x421034529418c6),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step116443 : Forces 14 118 13 [1,4,0,0,9,0,7,0,6,0,3,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step116444 : Forces 14 118 13 [1,4,12,0,9,0,7,0,6,0,3,8,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e3c731458841842082102),(714,p 0xb52899083873182108),(2143,p 0x1084063182108)] ?_
  decide +kernel

theorem step116445 : Forces 14 118 13 [1,4,0,12,9,0,7,0,6,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e4a0e4c831439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step169113 : Forces 14 118 15 [1,4,0,0,9,12,7,0,6,0,3,8,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step169114 : Forces 14 118 15 [1,4,14,0,9,12,7,0,6,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step178139 : Forces 14 118 16 [1,4,0,14,9,12,7,0,6,0,3,8,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step178140 : Forces 14 118 16 [1,4,15,14,9,12,7,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step178141 : Forces 14 118 16 [1,4,0,14,9,12,7,15,6,0,3,8,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step178142 : Forces 14 118 16 [1,4,0,14,9,12,7,0,6,15,3,8,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step169115 : Forces 14 118 15 [1,4,0,14,9,12,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step178139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178141⟩, True.intro⟩, step178142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169116 : Forces 14 118 15 [1,4,0,0,9,12,7,14,6,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step169117 : Forces 14 118 15 [1,4,0,0,9,12,7,0,6,14,3,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step151885 : Forces 14 118 14 [1,4,0,0,9,12,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step169113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169114⟩, step169115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169116⟩, True.intro⟩, step169117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116446 : Forces 14 118 13 [1,4,0,0,9,12,7,0,6,0,3,8,2] [] Required := by
  refine advance 10 13 ?_ step151885
  decide +kernel

theorem step116447 : Forces 14 118 13 [1,4,0,0,9,0,7,12,6,0,3,8,2] [] Required := by
  refine priced 10003 [(667,p 0x1b354918a40b51c990628f2c518828c2),(666,p 0xb52878c628b1c318818c2),(2000,p 0x18c61218c6)] ?_
  decide +kernel

theorem step116448 : Forces 14 118 13 [1,4,0,0,9,0,7,0,6,12,3,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step70004 : Forces 14 118 12 [1,4,0,0,9,0,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step116443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116444⟩, step116445⟩, True.intro⟩, step116446⟩, True.intro⟩, step116447⟩, True.intro⟩, step116448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37091 : Forces 14 118 11 [1,4,0,0,9,0,7,0,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step70004
  decide +kernel

theorem step19781 : Forces 14 118 10 [1,4,0,0,9,0,7,0,6,0,3,8,2] [] Required := by
  refine advance 11 13 ?_ step37091
  decide +kernel

theorem step19782 : Forces 14 118 10 [1,4,0,0,0,9,7,0,6,0,3,8,2] [] Required := by
  refine priced 8 [(1,p 0x366a924c941c4a0c3cd24418820c2),(2,p 0x842059218c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step19783 : Forces 14 118 10 [1,4,0,0,0,0,7,9,6,0,3,8,2] [] Required := by
  refine priced 9999 [(714,p 0x366a92354814a3934cf34518828c2),(715,p 0x14a50d2c91c318818c2),(714,p 0x1a59218c6),(714,p 0x63182108)] ?_
  decide +kernel

theorem step19784 : Forces 14 118 10 [1,4,0,0,0,0,7,0,6,9,3,8,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step10483 : Forces 14 118 9 [1,4,0,0,0,0,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step19778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19779⟩, step19780⟩, step19781⟩, step19782⟩, True.intro⟩, step19783⟩, True.intro⟩, step19784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4505 : Forces 14 118 8 [1,4,0,0,0,0,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step10476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10477⟩, step10478⟩, step10479⟩, step10480⟩, True.intro⟩, step10481⟩, True.intro⟩, step10482⟩, True.intro⟩, step10483⟩, True.intro⟩
  decide +kernel

theorem step10484 : Forces 14 118 9 [1,4,0,0,0,0,0,7,6,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd5245a9055344f34518828c2),(2,p 0x366b166ca52452904d13cd24418820c2),(2,p 0x6cd62c529444f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10485 : Forces 14 118 9 [1,4,8,0,0,0,0,7,6,0,3,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step10486 : Forces 14 118 9 [1,4,0,8,0,0,0,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(388,p 0x1b358b366a9235482e9a6414834618830c2),(49,p 0x1b358b366a9235482e9a6414834518828c2),(97,p 0x1b358b366a922d482699e31482c518828c2),(194,p 0x1b358b365a922d482699e31482c418820c2),(340,p 0xd9ac5972d492689a294824418820c2),(582,p 0xd9ac58f34529418c6)] ?_
  decide +kernel

theorem step10487 : Forces 14 118 9 [1,4,0,0,8,0,0,7,6,0,3,0,2] [] Required := by
  refine priced 10005 [(135,p 0x1b358b366a9235482e992629334618830c2),(263,p 0x1b358b366a9235482e992628f34618830c2),(78,p 0x1b358b366a9235482a992628f34618830c2),(263,p 0x1b358b366a9235482a992628f34518828c2),(554,p 0x6cd62c88c63091c318818c2),(99,p 0x366b163c63182108)] ?_
  decide +kernel

theorem step19785 : Forces 14 118 10 [1,4,0,0,0,8,0,7,6,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19786 : Forces 14 118 10 [1,4,9,0,0,8,0,7,6,0,3,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step19787 : Forces 14 118 10 [1,4,0,9,0,8,0,7,6,0,3,0,2] [] Required := by
  refine priced 10003 [(440,p 0xd9ac59b35491aa41724e626414834618830c2),(36,p 0xd9ac59b354916a41324e61e31482c518828c2),(183,p 0xd9ac59b2d4914a41324e61e314824418820c2),(550,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step19788 : Forces 14 118 10 [1,4,0,0,9,8,0,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(641,p 0xd9ac59b35491aa41724e612729134618830c2),(128,p 0xd9ac58b52888e730b1c318818c2),(193,p 0xd9ac58b52888e73091c318818c2),(64,p 0xd9ac58a52888e73091c318818c2),(320,p 0x366b16294a0e73891c318818c2),(192,p 0x366b161ce71218c6)] ?_
  decide +kernel

theorem step19789 : Forces 14 118 10 [1,4,0,0,0,8,9,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(261,p 0xd9ac59b35491aa40d51c5a8c4d33c618830c2),(87,p 0x6cd62cd9aa48b520528e4cf2c418820c2),(782,p 0x366b165cb52452903cd24418820c2),(435,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step19790 : Forces 14 118 10 [1,4,0,0,0,8,0,7,6,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19791 : Forces 14 118 10 [1,4,0,0,0,8,0,7,6,0,3,9,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d482649cc3cd2c418820c2),(834,p 0x2d4a2239cc3491c318818c2),(1666,p 0x739c59218c6),(1667,p 0x162108)] ?_
  decide +kernel

theorem step10488 : Forces 14 118 9 [1,4,0,0,0,8,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step19785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19786⟩, step19787⟩, step19788⟩, True.intro⟩, step19789⟩, True.intro⟩, True.intro⟩, step19790⟩, True.intro⟩, step19791⟩, True.intro⟩
  decide +kernel

theorem step10489 : Forces 14 118 9 [1,4,0,0,0,0,8,7,6,0,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x1b358b366a9235481aa3954d33c618830c2),(119,p 0x1b358b366a92354816a3934d134518828c2),(178,p 0x1b358b366a922d4814a39344f34518828c2),(119,p 0x1b358b366a922d4814a39344f2c518828c2),(119,p 0x6cd62cb94a49134b24318818c2),(298,p 0x6cd62cb94a4912cb24318818c2),(119,p 0x1b358b16a50f2cb1c318818c2),(536,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step10490 : Forces 14 118 9 [1,4,0,0,0,0,0,7,6,8,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b1255344f34518828c2),(2,p 0x6cd62c6b144d13cd24418820c2),(2,p 0x366b1644f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10491 : Forces 14 118 9 [1,4,0,0,0,0,0,7,6,0,3,8,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step4506 : Forces 14 118 8 [1,4,0,0,0,0,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step10484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10485⟩, step10486⟩, step10487⟩, step10488⟩, step10489⟩, True.intro⟩, True.intro⟩, step10490⟩, True.intro⟩, step10491⟩, True.intro⟩
  decide +kernel

theorem step4507 : Forces 14 118 8 [1,4,0,0,0,0,0,0,6,7,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49755344f34518828c2),(2,p 0x1b358b1ac5154d13cd24418820c2),(2,p 0xd9ac59344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4508 : Forces 14 118 8 [1,4,0,0,0,0,0,0,6,0,3,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9aa4954d33cd2c418820c2),(2,p 0x2279a59218c6)] ?_
  decide +kernel

theorem step2028 : Forces 14 118 7 [1,4,0,0,0,0,0,0,0,6,3,0,2] [] Required := by
  refine priced 10002 [(536,p 0x6cd62c6b146d755344f34518828c2),(238,p 0x6cd62c6b145d74d144d2c418820c2),(238,p 0x6cd62c6b145d54513cb24418820c2),(59,p 0x6cd62c6b145534513cb24318818c2),(60,p 0x6cd62c6b1455345134b24318818c2),(179,p 0x6cd62c6b1455345134b1c318818c2),(178,p 0x6cd62c6b1455144f34b1c318818c2)] ?_
  decide +kernel

theorem step2029 : Forces 14 118 7 [1,4,0,0,0,0,0,0,0,0,3,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a9a279a59218c6)] ?_
  decide +kernel

theorem step415 : Forces 14 118 5 [1,0,4,0,0,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0xd9ac59b6d755344f1883162882),(893,p 0xd9ac5974d344f34910830e1882),(179,p 0xd9ac5974d13cd2c910830e1882)] ?_
  decide +kernel

theorem step416 : Forces 14 118 5 [1,0,0,4,0,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ac59b6d74d34482905962882),(439,p 0xd9ac59b6d74d34472905962882),(87,p 0xd9ac59b5d34d13c62904922082),(176,p 0xd9ac59b5d34d13462904922082),(351,p 0xd9ac5995534d13462904922082),(175,p 0x366b164d13cd14a50a1082),(88,p 0xd9ac59344f18c60a1082),(88,p 0x21080a1082)] ?_
  decide +kernel

theorem step417 : Forces 14 118 5 [1,0,0,0,4,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ac59b6d74d320c51e5962882),(834,p 0xd9ac5974d344f18c51638e1882)] ?_
  decide +kernel

end Pure14L118
