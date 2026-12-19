import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8108 : Forces 14 118 9 [1,3,0,6,0,0,0,0,7,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa9a2394834518828c2),(2,p 0x366b166ca524aa689e314824418820c2),(2,p 0x366b16294a2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8109 : Forces 14 118 9 [1,3,8,6,0,0,0,0,7,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b366a925d54d11ca40c51852882942),(62,p 0x1b358b365a925534511ca40a51852882942),(27,p 0x1b358b365a9255344f18a40a51852882942),(418,p 0x366b166cb524aa689e3148),(27,p 0x366b166cb5249a679e3148),(10,p 0xd9ac58c5289a279a3148),(99,p 0xd9ac58b5289a279a2948),(275,p 0x366b16294a2689e314a),(89,p 0x366b16294a2689a314a),(10,p 0x366b16294a2289a294a),(179,p 0x1b358b2279a294a)] ?_
  decide +kernel

theorem step8110 : Forces 14 118 9 [1,3,0,6,8,0,0,0,7,0,5,0,2] [] Required := by
  refine priced 10001 [(851,p 0x1b358b366a925d54c8314398834518828c2),(213,p 0x1b358b2e52924d344731431882c418820c2),(213,p 0x6cc62c99e318c)] ?_
  decide +kernel

theorem step16679 : Forces 14 118 10 [1,3,0,6,0,8,0,0,7,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16680 : Forces 14 118 10 [1,3,9,6,0,8,0,0,7,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492ea9273111ca40c51852882942),(62,p 0xd9ac59b2d492a99073111ca40a51852882942),(27,p 0xd9ac59b2d492a990730f18a40a51852882942),(418,p 0x1b358b365a9255320e61e3148),(27,p 0x1b358b365a924d31ce61e3148),(10,p 0x6cd62c62944d11ce61a3148),(99,p 0x6cd62c5a944d11ce61a2948),(275,p 0x1b358b14a513447398314a),(89,p 0x6cd62c52944c839c314a),(10,p 0x6cd62c529444839c294a),(179,p 0x366b1644739c294a)] ?_
  decide +kernel

theorem step16681 : Forces 14 118 10 [1,3,0,6,9,8,0,0,7,0,5,0,2] [] Required := by
  refine priced 10006 [(313,p 0xd9ac59b35492ea92730839439c834618830c2),(312,p 0xd9ac59b35492ea92730839439c834518828c2),(313,p 0xd9ac59b35492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step30793 : Forces 14 118 11 [1,3,0,6,0,8,9,0,7,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e250622394834518828c2),(2,p 0xd9ac59b29492a4a0e21061e314824418820c2),(2,p 0x6cd62c52944c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30794 : Forces 14 118 11 [1,3,10,6,0,8,9,0,7,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x6cd62cd9aa49729071283111ca40c51852882942),(62,p 0x6cd62cd96a49525071083111ca40a51852882942),(27,p 0x6cd62cd96a495250710830f18a40a51852882942),(418,p 0xd9ac59b2d492a4a0e21061e3148),(27,p 0x6cd62cd96a49325071e3148),(10,p 0x1b358b18a51321071a3148),(99,p 0x1b358b16a51321071a2948),(364,p 0x6cd62c52944c841c314a),(10,p 0x6cd62c529444841c294a),(179,p 0xd9ac588420294a)] ?_
  decide +kernel

theorem step30795 : Forces 14 118 11 [1,3,0,6,10,8,9,0,7,0,5,0,2] [] Required := by
  refine priced 200 [(5,p 0x6cd62cd9aa4992d071483094144a083c718838c2),(1,p 0x6cd62cd9aa497290712830941442083c718838c2),(10,p 0x366b166cd524b948389418420a34518828c2),(1,p 0x366b166cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step30796 : Forces 14 118 11 [1,3,0,6,0,8,9,10,7,0,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step30797 : Forces 14 118 11 [1,3,0,6,0,8,9,0,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step30798 : Forces 14 118 11 [1,3,0,6,0,8,9,0,7,0,5,10,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step16682 : Forces 14 118 10 [1,3,0,6,0,8,9,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step30793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30794⟩, True.intro⟩, step30795⟩, True.intro⟩, True.intro⟩, step30796⟩, True.intro⟩, step30797⟩, True.intro⟩, step30798⟩, True.intro⟩
  decide +kernel

theorem step30799 : Forces 14 118 11 [1,3,0,6,0,8,0,9,7,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30800 : Forces 14 118 11 [1,3,10,6,0,8,0,9,7,0,5,0,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step30801 : Forces 14 118 11 [1,3,0,6,10,8,0,9,7,0,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step30802 : Forces 14 118 11 [1,3,0,6,0,8,10,9,7,0,5,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step30803 : Forces 14 118 11 [1,3,0,6,0,8,0,9,7,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49524e622394834518828c2),(2,p 0x1b358b1ac51320e61e314824418820c2),(2,p 0x366b16447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step57049 : Forces 14 118 12 [1,3,0,6,0,8,0,9,7,0,5,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step57050 : Forces 14 118 12 [1,3,11,6,0,8,0,9,7,0,5,10,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step57051 : Forces 14 118 12 [1,3,0,6,11,8,0,9,7,0,5,10,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step139030 : Forces 14 118 14 [1,3,0,6,0,8,11,9,7,0,5,10,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139031 : Forces 14 118 14 [1,3,13,6,0,8,11,9,7,0,5,10,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step139032 : Forces 14 118 14 [1,3,0,6,13,8,11,9,7,0,5,10,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step139033 : Forces 14 118 14 [1,3,0,6,0,8,11,9,7,13,5,10,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step98003 : Forces 14 118 13 [1,3,0,6,0,8,11,9,7,0,5,10,2] [] Required := by
  refine splitGap ?_ step139030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139031⟩, True.intro⟩, step139032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57052 : Forces 14 118 12 [1,3,0,6,0,8,11,9,7,0,5,10,2] [] Required := by
  refine advance 11 13 ?_ step98003
  decide +kernel

theorem step57053 : Forces 14 118 12 [1,3,0,6,0,8,0,9,7,11,5,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step30804 : Forces 14 118 11 [1,3,0,6,0,8,0,9,7,0,5,10,2] [] Required := by
  refine splitGap ?_ step57049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57050⟩, True.intro⟩, step57051⟩, True.intro⟩, step57052⟩, True.intro⟩, True.intro⟩, step57053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16683 : Forces 14 118 10 [1,3,0,6,0,8,0,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step30799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30800⟩, True.intro⟩, step30801⟩, True.intro⟩, step30802⟩, True.intro⟩, True.intro⟩, step30803⟩, True.intro⟩, step30804⟩, True.intro⟩
  decide +kernel

theorem step16684 : Forces 14 118 10 [1,3,0,6,0,8,0,0,7,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30805 : Forces 14 118 11 [1,3,0,6,0,8,0,0,7,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step30806 : Forces 14 118 11 [1,3,10,6,0,8,0,0,7,0,5,9,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step30807 : Forces 14 118 11 [1,3,0,6,10,8,0,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step98004 : Forces 14 118 13 [1,3,0,6,0,8,10,0,7,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98005 : Forces 14 118 13 [1,3,12,6,0,8,10,0,7,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98006 : Forces 14 118 13 [1,3,0,6,12,8,10,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step139034 : Forces 14 118 14 [1,3,0,6,0,8,10,12,7,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139035 : Forces 14 118 14 [1,3,13,6,0,8,10,12,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step139036 : Forces 14 118 14 [1,3,0,6,13,8,10,12,7,0,5,9,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139037 : Forces 14 118 14 [1,3,0,6,0,8,10,12,7,13,5,9,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step98007 : Forces 14 118 13 [1,3,0,6,0,8,10,12,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step139034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139035⟩, True.intro⟩, step139036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98008 : Forces 14 118 13 [1,3,0,6,0,8,10,0,7,12,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57054 : Forces 14 118 12 [1,3,0,6,0,8,10,0,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step98004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98005⟩, True.intro⟩, step98006⟩, True.intro⟩, True.intro⟩, step98007⟩, True.intro⟩, step98008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30808 : Forces 14 118 11 [1,3,0,6,0,8,10,0,7,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57054
  decide +kernel

theorem step98009 : Forces 14 118 13 [1,3,0,6,0,8,0,10,7,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step98010 : Forces 14 118 13 [1,3,12,6,0,8,0,10,7,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98011 : Forces 14 118 13 [1,3,0,6,12,8,0,10,7,0,5,9,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839441c834618830c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step139038 : Forces 14 118 14 [1,3,0,6,0,8,12,10,7,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139039 : Forces 14 118 14 [1,3,13,6,0,8,12,10,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step139040 : Forces 14 118 14 [1,3,0,6,13,8,12,10,7,0,5,9,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520528e34618830c2)] ?_
  decide +kernel

theorem step139041 : Forces 14 118 14 [1,3,0,6,0,8,12,10,7,13,5,9,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step98012 : Forces 14 118 13 [1,3,0,6,0,8,12,10,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step139038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139039⟩, True.intro⟩, step139040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98013 : Forces 14 118 13 [1,3,0,6,0,8,0,10,7,12,5,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57055 : Forces 14 118 12 [1,3,0,6,0,8,0,10,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step98009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98010⟩, True.intro⟩, step98011⟩, True.intro⟩, step98012⟩, True.intro⟩, True.intro⟩, step98013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30809 : Forces 14 118 11 [1,3,0,6,0,8,0,10,7,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57055
  decide +kernel

theorem step30810 : Forces 14 118 11 [1,3,0,6,0,8,0,0,7,10,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step16685 : Forces 14 118 10 [1,3,0,6,0,8,0,0,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step30805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30806⟩, True.intro⟩, step30807⟩, True.intro⟩, step30808⟩, step30809⟩, True.intro⟩, step30810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8111 : Forces 14 118 9 [1,3,0,6,0,8,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step16679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16680⟩, True.intro⟩, step16681⟩, True.intro⟩, step16682⟩, step16683⟩, True.intro⟩, step16684⟩, True.intro⟩, step16685⟩, True.intro⟩
  decide +kernel

theorem step16686 : Forces 14 118 10 [1,3,0,6,0,0,8,0,7,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16687 : Forces 14 118 10 [1,3,9,6,0,0,8,0,7,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step16688 : Forces 14 118 10 [1,3,0,6,9,0,8,0,7,0,5,0,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ac59b35492e520e4c8314398834518828c2),(170,p 0xd9ac5972d49264a0e4c831439882c518828c2),(339,p 0xc6304210)] ?_
  decide +kernel

theorem step30811 : Forces 14 118 11 [1,3,0,6,0,9,8,0,7,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e250622394834518828c2),(2,p 0xd9ac59b29492a4a0e21061e314824418820c2),(2,p 0x6cd62c52944c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30812 : Forces 14 118 11 [1,3,10,6,0,9,8,0,7,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x6cd62cd9aa49729071283111ca40c51852882942),(62,p 0x6cd62cd96a49525071083111ca40a51852882942),(27,p 0x6cd62cd96a495250710830f18a40a51852882942),(418,p 0xd9ac59b2d492a4a0e21061e3148),(27,p 0x6cd62cd96a49325071e3148),(10,p 0x1b358b18a51321071a3148),(99,p 0x1b358b16a51321071a2948),(364,p 0x6cd62c52944c841c314a),(10,p 0x6cd62c529444841c294a),(179,p 0xd9ac588420294a)] ?_
  decide +kernel

theorem step30813 : Forces 14 118 11 [1,3,0,6,10,9,8,0,7,0,5,0,2] [] Required := by
  refine priced 200 [(5,p 0x6cd62cd9aa4992d071483094144a083c718838c2),(1,p 0x6cd62cd9aa497290712830941442083c718838c2),(10,p 0x366b166cd524b948389418420a34518828c2),(1,p 0x366b166cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step30814 : Forces 14 118 11 [1,3,0,6,0,9,8,10,7,0,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step30815 : Forces 14 118 11 [1,3,0,6,0,9,8,0,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step30816 : Forces 14 118 11 [1,3,0,6,0,9,8,0,7,0,5,10,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step16689 : Forces 14 118 10 [1,3,0,6,0,9,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step30811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30812⟩, True.intro⟩, step30813⟩, True.intro⟩, True.intro⟩, step30814⟩, True.intro⟩, step30815⟩, True.intro⟩, step30816⟩, True.intro⟩
  decide +kernel

theorem step30817 : Forces 14 118 11 [1,3,0,6,0,0,8,9,7,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a40a51c9a2394834518828c2),(2,p 0x6cd62cd94a48a52089e314824418820c2),(2,p 0x366b16294a1e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30818 : Forces 14 118 11 [1,3,10,6,0,0,8,9,7,0,5,0,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step30819 : Forces 14 118 11 [1,3,0,6,10,0,8,9,7,0,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step30820 : Forces 14 118 11 [1,3,0,6,0,10,8,9,7,0,5,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step30821 : Forces 14 118 11 [1,3,0,6,0,0,8,9,7,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step30822 : Forces 14 118 11 [1,3,0,6,0,0,8,9,7,0,5,10,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step16690 : Forces 14 118 10 [1,3,0,6,0,0,8,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step30817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30818⟩, True.intro⟩, step30819⟩, step30820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30821⟩, True.intro⟩, step30822⟩, True.intro⟩
  decide +kernel

theorem step16691 : Forces 14 118 10 [1,3,0,6,0,0,8,0,7,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30823 : Forces 14 118 11 [1,3,0,6,0,0,8,0,7,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30824 : Forces 14 118 11 [1,3,10,6,0,0,8,0,7,0,5,9,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step30825 : Forces 14 118 11 [1,3,0,6,10,0,8,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step98014 : Forces 14 118 13 [1,3,0,6,0,10,8,0,7,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98015 : Forces 14 118 13 [1,3,12,6,0,10,8,0,7,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98016 : Forces 14 118 13 [1,3,0,6,12,10,8,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step139042 : Forces 14 118 14 [1,3,0,6,0,10,8,12,7,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139043 : Forces 14 118 14 [1,3,13,6,0,10,8,12,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step139044 : Forces 14 118 14 [1,3,0,6,13,10,8,12,7,0,5,9,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139045 : Forces 14 118 14 [1,3,0,6,0,10,8,12,7,13,5,9,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step98017 : Forces 14 118 13 [1,3,0,6,0,10,8,12,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step139042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139043⟩, True.intro⟩, step139044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98018 : Forces 14 118 13 [1,3,0,6,0,10,8,0,7,12,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57056 : Forces 14 118 12 [1,3,0,6,0,10,8,0,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step98014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98015⟩, True.intro⟩, step98016⟩, True.intro⟩, True.intro⟩, step98017⟩, True.intro⟩, step98018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30826 : Forces 14 118 11 [1,3,0,6,0,10,8,0,7,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57056
  decide +kernel

theorem step98019 : Forces 14 118 13 [1,3,0,6,0,0,8,10,7,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step98020 : Forces 14 118 13 [1,3,12,6,0,0,8,10,7,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98021 : Forces 14 118 13 [1,3,0,6,12,0,8,10,7,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step139046 : Forces 14 118 14 [1,3,0,6,0,12,8,10,7,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139047 : Forces 14 118 14 [1,3,13,6,0,12,8,10,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step139048 : Forces 14 118 14 [1,3,0,6,13,12,8,10,7,0,5,9,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step139049 : Forces 14 118 14 [1,3,0,6,0,12,8,10,7,13,5,9,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98022 : Forces 14 118 13 [1,3,0,6,0,12,8,10,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step139046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139047⟩, True.intro⟩, step139048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98023 : Forces 14 118 13 [1,3,0,6,0,0,8,10,7,12,5,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57057 : Forces 14 118 12 [1,3,0,6,0,0,8,10,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step98019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98020⟩, True.intro⟩, step98021⟩, step98022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30827 : Forces 14 118 11 [1,3,0,6,0,0,8,10,7,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57057
  decide +kernel

theorem step30828 : Forces 14 118 11 [1,3,0,6,0,0,8,0,7,10,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step16692 : Forces 14 118 10 [1,3,0,6,0,0,8,0,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step30823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30824⟩, True.intro⟩, step30825⟩, step30826⟩, True.intro⟩, step30827⟩, True.intro⟩, step30828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8112 : Forces 14 118 9 [1,3,0,6,0,0,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step16686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16687⟩, True.intro⟩, step16688⟩, step16689⟩, True.intro⟩, step16690⟩, True.intro⟩, step16691⟩, True.intro⟩, step16692⟩, True.intro⟩
  decide +kernel

theorem step16693 : Forces 14 118 10 [1,3,0,6,0,0,0,8,7,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a9a2394834518828c2),(2,p 0x1b358b36529229482689e314824418820c2),(2,p 0xd9ac58a52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16694 : Forces 14 118 10 [1,3,9,6,0,0,0,8,7,0,5,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step16695 : Forces 14 118 10 [1,3,0,6,9,0,0,8,7,0,5,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step30829 : Forces 14 118 11 [1,3,0,6,0,9,0,8,7,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30830 : Forces 14 118 11 [1,3,10,6,0,9,0,8,7,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x6cd62cd9aa48b520a9273111ca40c51852882942),(62,p 0x6cd62cd96a48a52099073111ca40a51852882942),(27,p 0x6cd62cd96a48a520990730f18a40a51852882942),(418,p 0xd9ac59b2d4914a41320e61e3148),(27,p 0x6cd62cd96a4931ce61e3148),(10,p 0x1b358b18a5111ce61a3148),(99,p 0x1b358b16a5111ce61a2948),(275,p 0x6cd62c5294447398314a),(89,p 0x1b358b14a50839c314a),(10,p 0x1b358b14a50839c294a),(179,p 0xd9ac58739c294a)] ?_
  decide +kernel

theorem step30831 : Forces 14 118 11 [1,3,0,6,10,9,0,8,7,0,5,0,2] [] Required := by
  refine priced 10004 [(192,p 0x6cd62cd9aa48b520a92730839439c834618830c2),(577,p 0x6cd62cd9aa48b520a92730839439c834518828c2),(193,p 0x6cd62cd96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step30832 : Forces 14 118 11 [1,3,0,6,0,9,10,8,7,0,5,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step30833 : Forces 14 118 11 [1,3,0,6,0,9,0,8,7,10,5,0,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step30834 : Forces 14 118 11 [1,3,0,6,0,9,0,8,7,0,5,10,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step16696 : Forces 14 118 10 [1,3,0,6,0,9,0,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step30829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30830⟩, True.intro⟩, step30831⟩, True.intro⟩, step30832⟩, True.intro⟩, True.intro⟩, step30833⟩, True.intro⟩, step30834⟩, True.intro⟩
  decide +kernel

theorem step16697 : Forces 14 118 10 [1,3,0,6,0,0,9,8,7,0,5,0,2] [] Required := by
  refine priced 10000 [(175,p 0xd9ac59b35491aa40b51caa6494834618830c2),(527,p 0xd9ac59b354916a40a51c9a239482c518828c2),(351,p 0x366b165ca52489a314824418820c2),(175,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step16698 : Forces 14 118 10 [1,3,0,6,0,0,0,8,7,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a9a2394834518828c2),(2,p 0x366b16358a2689e314824418820c2),(2,p 0x6cd62c89e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30835 : Forces 14 118 11 [1,3,0,6,0,0,0,8,7,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step30836 : Forces 14 118 11 [1,3,10,6,0,0,0,8,7,0,5,9,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step30837 : Forces 14 118 11 [1,3,0,6,10,0,0,8,7,0,5,9,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step98024 : Forces 14 118 13 [1,3,0,6,0,10,0,8,7,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step98025 : Forces 14 118 13 [1,3,12,6,0,10,0,8,7,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98026 : Forces 14 118 13 [1,3,0,6,12,10,0,8,7,0,5,9,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839441c834618830c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step139050 : Forces 14 118 14 [1,3,0,6,0,10,12,8,7,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139051 : Forces 14 118 14 [1,3,13,6,0,10,12,8,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step185334 : Forces 14 118 18 [1,3,0,6,13,10,12,8,7,0,5,9,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185335 : Forces 14 118 18 [1,3,17,6,13,10,12,8,7,0,5,9,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step185336 : Forces 14 118 18 [1,3,0,6,13,10,12,8,7,17,5,9,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step181774 : Forces 14 118 17 [1,3,0,6,13,10,12,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step185334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175295 : Forces 14 118 16 [1,3,0,6,13,10,12,8,7,0,5,9,2] [] Required := by
  refine advance 10 13 ?_ step181774
  decide +kernel

theorem step164594 : Forces 14 118 15 [1,3,0,6,13,10,12,8,7,0,5,9,2] [] Required := by
  refine advance 7 9 ?_ step175295
  decide +kernel

theorem step139052 : Forces 14 118 14 [1,3,0,6,13,10,12,8,7,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step164594
  decide +kernel

theorem step139053 : Forces 14 118 14 [1,3,0,6,0,10,12,8,7,13,5,9,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step98027 : Forces 14 118 13 [1,3,0,6,0,10,12,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step139050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139051⟩, True.intro⟩, step139052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98028 : Forces 14 118 13 [1,3,0,6,0,10,0,8,7,12,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step57058 : Forces 14 118 12 [1,3,0,6,0,10,0,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step98024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98025⟩, True.intro⟩, step98026⟩, True.intro⟩, step98027⟩, True.intro⟩, True.intro⟩, step98028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30838 : Forces 14 118 11 [1,3,0,6,0,10,0,8,7,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57058
  decide +kernel

theorem step98029 : Forces 14 118 13 [1,3,0,6,0,0,10,8,7,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step98030 : Forces 14 118 13 [1,3,12,6,0,0,10,8,7,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98031 : Forces 14 118 13 [1,3,0,6,12,0,10,8,7,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step139054 : Forces 14 118 14 [1,3,0,6,0,12,10,8,7,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139055 : Forces 14 118 14 [1,3,13,6,0,12,10,8,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step139056 : Forces 14 118 14 [1,3,0,6,13,12,10,8,7,0,5,9,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step139057 : Forces 14 118 14 [1,3,0,6,0,12,10,8,7,13,5,9,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98032 : Forces 14 118 13 [1,3,0,6,0,12,10,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step139054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139055⟩, True.intro⟩, step139056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98033 : Forces 14 118 13 [1,3,0,6,0,0,10,8,7,12,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step57059 : Forces 14 118 12 [1,3,0,6,0,0,10,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step98029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98030⟩, True.intro⟩, step98031⟩, step98032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30839 : Forces 14 118 11 [1,3,0,6,0,0,10,8,7,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57059
  decide +kernel

theorem step30840 : Forces 14 118 11 [1,3,0,6,0,0,0,8,7,10,5,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step16699 : Forces 14 118 10 [1,3,0,6,0,0,0,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step30835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30836⟩, True.intro⟩, step30837⟩, step30838⟩, step30839⟩, True.intro⟩, True.intro⟩, step30840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8113 : Forces 14 118 9 [1,3,0,6,0,0,0,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step16693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16694⟩, True.intro⟩, step16695⟩, step16696⟩, step16697⟩, True.intro⟩, True.intro⟩, step16698⟩, True.intro⟩, step16699⟩, True.intro⟩
  decide +kernel

theorem step8114 : Forces 14 118 9 [1,3,0,6,0,0,0,0,7,8,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa9a2394834518828c2),(2,p 0xd9ac58d628aa689e314824418820c2),(2,p 0x1b358b2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16700 : Forces 14 118 10 [1,3,0,6,0,0,0,0,7,0,5,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step16701 : Forces 14 118 10 [1,3,9,6,0,0,0,0,7,0,5,8,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step16702 : Forces 14 118 10 [1,3,0,6,9,0,0,0,7,0,5,8,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step57060 : Forces 14 118 12 [1,3,0,6,0,9,0,0,7,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step57061 : Forces 14 118 12 [1,3,11,6,0,9,0,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step57062 : Forces 14 118 12 [1,3,0,6,11,9,0,0,7,0,5,8,2] [] Required := by
  refine priced 9995 [(312,p 0x1b35492ea92730839441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(312,p 0x1b35492e992730839439c834518828c2),(625,p 0x2239ce)] ?_
  decide +kernel

theorem step98034 : Forces 14 118 13 [1,3,0,6,0,9,11,0,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98035 : Forces 14 118 13 [1,3,12,6,0,9,11,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98036 : Forces 14 118 13 [1,3,0,6,12,9,11,0,7,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b928389418420a34518828c2)] ?_
  decide +kernel

theorem step164595 : Forces 14 118 15 [1,3,0,6,0,9,11,12,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164596 : Forces 14 118 15 [1,3,14,6,0,9,11,12,7,0,5,8,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step164597 : Forces 14 118 15 [1,3,0,6,14,9,11,12,7,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164598 : Forces 14 118 15 [1,3,0,6,0,9,11,12,7,14,5,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139058 : Forces 14 118 14 [1,3,0,6,0,9,11,12,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164596⟩, True.intro⟩, step164597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98037 : Forces 14 118 13 [1,3,0,6,0,9,11,12,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139058
  decide +kernel

theorem step98038 : Forces 14 118 13 [1,3,0,6,0,9,11,0,7,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57063 : Forces 14 118 12 [1,3,0,6,0,9,11,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98035⟩, True.intro⟩, step98036⟩, True.intro⟩, True.intro⟩, step98037⟩, True.intro⟩, step98038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98039 : Forces 14 118 13 [1,3,0,6,0,9,0,11,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step98040 : Forces 14 118 13 [1,3,12,6,0,9,0,11,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98041 : Forces 14 118 13 [1,3,0,6,12,9,0,11,7,0,5,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step164599 : Forces 14 118 15 [1,3,0,6,0,9,12,11,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164600 : Forces 14 118 15 [1,3,14,6,0,9,12,11,7,0,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step164601 : Forces 14 118 15 [1,3,0,6,14,9,12,11,7,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164602 : Forces 14 118 15 [1,3,0,6,0,9,12,11,7,14,5,8,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step139059 : Forces 14 118 14 [1,3,0,6,0,9,12,11,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164600⟩, True.intro⟩, step164601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98042 : Forces 14 118 13 [1,3,0,6,0,9,12,11,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139059
  decide +kernel

theorem step98043 : Forces 14 118 13 [1,3,0,6,0,9,0,11,7,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step57064 : Forces 14 118 12 [1,3,0,6,0,9,0,11,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98040⟩, True.intro⟩, step98041⟩, True.intro⟩, step98042⟩, True.intro⟩, True.intro⟩, step98043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57065 : Forces 14 118 12 [1,3,0,6,0,9,0,0,7,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step30841 : Forces 14 118 11 [1,3,0,6,0,9,0,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step57060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57061⟩, True.intro⟩, step57062⟩, True.intro⟩, step57063⟩, step57064⟩, True.intro⟩, step57065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16703 : Forces 14 118 10 [1,3,0,6,0,9,0,0,7,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step30841
  decide +kernel

theorem step57066 : Forces 14 118 12 [1,3,0,6,0,0,9,0,7,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57067 : Forces 14 118 12 [1,3,11,6,0,0,9,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step57068 : Forces 14 118 12 [1,3,0,6,11,0,9,0,7,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step98044 : Forces 14 118 13 [1,3,0,6,0,11,9,0,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98045 : Forces 14 118 13 [1,3,12,6,0,11,9,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98046 : Forces 14 118 13 [1,3,0,6,12,11,9,0,7,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step164603 : Forces 14 118 15 [1,3,0,6,0,11,9,12,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164604 : Forces 14 118 15 [1,3,14,6,0,11,9,12,7,0,5,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step164605 : Forces 14 118 15 [1,3,0,6,14,11,9,12,7,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step164606 : Forces 14 118 15 [1,3,0,6,0,11,9,12,7,14,5,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139060 : Forces 14 118 14 [1,3,0,6,0,11,9,12,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164604⟩, True.intro⟩, step164605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98047 : Forces 14 118 13 [1,3,0,6,0,11,9,12,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139060
  decide +kernel

theorem step98048 : Forces 14 118 13 [1,3,0,6,0,11,9,0,7,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57069 : Forces 14 118 12 [1,3,0,6,0,11,9,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98045⟩, True.intro⟩, step98046⟩, True.intro⟩, True.intro⟩, step98047⟩, True.intro⟩, step98048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98049 : Forces 14 118 13 [1,3,0,6,0,0,9,11,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step98050 : Forces 14 118 13 [1,3,12,6,0,0,9,11,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98051 : Forces 14 118 13 [1,3,0,6,12,0,9,11,7,0,5,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step164607 : Forces 14 118 15 [1,3,0,6,0,12,9,11,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164608 : Forces 14 118 15 [1,3,14,6,0,12,9,11,7,0,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step164609 : Forces 14 118 15 [1,3,0,6,14,12,9,11,7,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step164610 : Forces 14 118 15 [1,3,0,6,0,12,9,11,7,14,5,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step139061 : Forces 14 118 14 [1,3,0,6,0,12,9,11,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164608⟩, True.intro⟩, step164609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98052 : Forces 14 118 13 [1,3,0,6,0,12,9,11,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139061
  decide +kernel

theorem step98053 : Forces 14 118 13 [1,3,0,6,0,0,9,11,7,12,5,8,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step57070 : Forces 14 118 12 [1,3,0,6,0,0,9,11,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98050⟩, True.intro⟩, step98051⟩, step98052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57071 : Forces 14 118 12 [1,3,0,6,0,0,9,0,7,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30842 : Forces 14 118 11 [1,3,0,6,0,0,9,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step57066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57067⟩, True.intro⟩, step57068⟩, step57069⟩, True.intro⟩, step57070⟩, True.intro⟩, step57071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16704 : Forces 14 118 10 [1,3,0,6,0,0,9,0,7,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step30842
  decide +kernel

theorem step57072 : Forces 14 118 12 [1,3,0,6,0,0,0,9,7,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step57073 : Forces 14 118 12 [1,3,11,6,0,0,0,9,7,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step57074 : Forces 14 118 12 [1,3,0,6,11,0,0,9,7,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x1b354916a4134c731439882c518828c2),(1,p 0x3c631818c6),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step98054 : Forces 14 118 13 [1,3,0,6,0,11,0,9,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step98055 : Forces 14 118 13 [1,3,12,6,0,11,0,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164611 : Forces 14 118 15 [1,3,0,6,12,11,0,9,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164612 : Forces 14 118 15 [1,3,14,6,12,11,0,9,7,0,5,8,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step164613 : Forces 14 118 15 [1,3,0,6,12,11,14,9,7,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164614 : Forces 14 118 15 [1,3,0,6,12,11,0,9,7,14,5,8,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step139062 : Forces 14 118 14 [1,3,0,6,12,11,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164613⟩, True.intro⟩, True.intro⟩, step164614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98056 : Forces 14 118 13 [1,3,0,6,12,11,0,9,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139062
  decide +kernel

theorem step164615 : Forces 14 118 15 [1,3,0,6,0,11,12,9,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164616 : Forces 14 118 15 [1,3,14,6,0,11,12,9,7,0,5,8,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step185337 : Forces 14 118 18 [1,3,0,6,14,11,12,9,7,0,5,8,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185338 : Forces 14 118 18 [1,3,17,6,14,11,12,9,7,0,5,8,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step185339 : Forces 14 118 18 [1,3,0,6,14,11,12,9,7,17,5,8,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step181775 : Forces 14 118 17 [1,3,0,6,14,11,12,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step185337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175296 : Forces 14 118 16 [1,3,0,6,14,11,12,9,7,0,5,8,2] [] Required := by
  refine advance 7 9 ?_ step181775
  decide +kernel

theorem step164617 : Forces 14 118 15 [1,3,0,6,14,11,12,9,7,0,5,8,2] [] Required := by
  refine advance 10 13 ?_ step175296
  decide +kernel

theorem step164618 : Forces 14 118 15 [1,3,0,6,0,11,12,9,7,14,5,8,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step139063 : Forces 14 118 14 [1,3,0,6,0,11,12,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164616⟩, True.intro⟩, step164617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98057 : Forces 14 118 13 [1,3,0,6,0,11,12,9,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139063
  decide +kernel

theorem step98058 : Forces 14 118 13 [1,3,0,6,0,11,0,9,7,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step57075 : Forces 14 118 12 [1,3,0,6,0,11,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98055⟩, True.intro⟩, step98056⟩, True.intro⟩, step98057⟩, True.intro⟩, True.intro⟩, step98058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98059 : Forces 14 118 13 [1,3,0,6,0,0,11,9,7,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step98060 : Forces 14 118 13 [1,3,12,6,0,0,11,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164619 : Forces 14 118 15 [1,3,0,6,12,0,11,9,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164620 : Forces 14 118 15 [1,3,14,6,12,0,11,9,7,0,5,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step185340 : Forces 14 118 18 [1,3,0,6,12,14,11,9,7,0,5,8,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185341 : Forces 14 118 18 [1,3,17,6,12,14,11,9,7,0,5,8,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step185342 : Forces 14 118 18 [1,3,0,6,12,14,11,9,7,17,5,8,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step181776 : Forces 14 118 17 [1,3,0,6,12,14,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step185340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175297 : Forces 14 118 16 [1,3,0,6,12,14,11,9,7,0,5,8,2] [] Required := by
  refine advance 7 9 ?_ step181776
  decide +kernel

theorem step164621 : Forces 14 118 15 [1,3,0,6,12,14,11,9,7,0,5,8,2] [] Required := by
  refine advance 10 13 ?_ step175297
  decide +kernel

theorem step164622 : Forces 14 118 15 [1,3,0,6,12,0,11,9,7,14,5,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step139064 : Forces 14 118 14 [1,3,0,6,12,0,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164620⟩, True.intro⟩, True.intro⟩, step164621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98061 : Forces 14 118 13 [1,3,0,6,12,0,11,9,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139064
  decide +kernel

theorem step164623 : Forces 14 118 15 [1,3,0,6,0,12,11,9,7,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164624 : Forces 14 118 15 [1,3,14,6,0,12,11,9,7,0,5,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step164625 : Forces 14 118 15 [1,3,0,6,14,12,11,9,7,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step164626 : Forces 14 118 15 [1,3,0,6,0,12,11,9,7,14,5,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step139065 : Forces 14 118 14 [1,3,0,6,0,12,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step164623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164624⟩, True.intro⟩, step164625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98062 : Forces 14 118 13 [1,3,0,6,0,12,11,9,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139065
  decide +kernel

theorem step98063 : Forces 14 118 13 [1,3,0,6,0,0,11,9,7,12,5,8,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step57076 : Forces 14 118 12 [1,3,0,6,0,0,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step98059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98060⟩, True.intro⟩, step98061⟩, step98062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57077 : Forces 14 118 12 [1,3,0,6,0,0,0,9,7,11,5,8,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step30843 : Forces 14 118 11 [1,3,0,6,0,0,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step57072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57073⟩, True.intro⟩, step57074⟩, step57075⟩, step57076⟩, True.intro⟩, True.intro⟩, step57077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16705 : Forces 14 118 10 [1,3,0,6,0,0,0,9,7,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step30843
  decide +kernel

theorem step16706 : Forces 14 118 10 [1,3,0,6,0,0,0,0,7,9,5,8,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step8115 : Forces 14 118 9 [1,3,0,6,0,0,0,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step16700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16701⟩, True.intro⟩, step16702⟩, step16703⟩, step16704⟩, step16705⟩, True.intro⟩, step16706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3414 : Forces 14 118 8 [1,3,0,6,0,0,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step8108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8109⟩, True.intro⟩, step8110⟩, step8111⟩, step8112⟩, step8113⟩, True.intro⟩, step8114⟩, True.intro⟩, step8115⟩, True.intro⟩
  decide +kernel

theorem step3415 : Forces 14 118 8 [1,3,0,6,0,0,0,0,0,7,5,0,2] [] Required := by
  refine priced 10004 [(439,p 0x366b16358a36daa9a2414834518828c2),(87,p 0x366b16358a2eaa289e31482c518828c2),(88,p 0x366b16358a2eaa289e31482c418820c2),(614,p 0x366b16358a2eaa289e314824418820c2),(88,p 0x366b16358a2e9a279a314824418820c2),(88,p 0x1b358b2279a294a)] ?_
  decide +kernel

end Pure14L118
