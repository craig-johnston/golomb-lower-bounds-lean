import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7466 : Forces 13 101 7 [1,0,0,0,3,0,5,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step36243 : Forces 13 101 9 [1,6,0,0,3,0,5,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76720 : Forces 13 101 10 [1,6,8,0,3,0,5,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76721 : Forces 13 101 10 [1,6,8,9,3,0,5,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step76722 : Forces 13 101 10 [1,6,8,0,3,9,5,0,4,0,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step76723 : Forces 13 101 10 [1,6,8,0,3,0,5,9,4,0,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step136838 : Forces 13 101 11 [1,6,8,0,3,0,5,0,4,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136839 : Forces 13 101 11 [1,6,8,10,3,0,5,0,4,9,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step136840 : Forces 13 101 11 [1,6,8,0,3,10,5,0,4,9,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step136841 : Forces 13 101 11 [1,6,8,0,3,0,5,10,4,9,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step136842 : Forces 13 101 11 [1,6,8,0,3,0,5,0,4,9,10,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step76724 : Forces 13 101 10 [1,6,8,0,3,0,5,0,4,9,0,2] [] Required := by
  refine splitGap ?_ step136838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136839⟩, True.intro⟩, step136840⟩, True.intro⟩, step136841⟩, True.intro⟩, True.intro⟩, step136842⟩, True.intro⟩
  decide +kernel

theorem step136843 : Forces 13 101 11 [1,6,8,0,3,0,5,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136844 : Forces 13 101 11 [1,6,8,10,3,0,5,0,4,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step136845 : Forces 13 101 11 [1,6,8,0,3,10,5,0,4,0,9,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step136846 : Forces 13 101 11 [1,6,8,0,3,0,5,10,4,0,9,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step136847 : Forces 13 101 11 [1,6,8,0,3,0,5,0,4,10,9,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step76725 : Forces 13 101 10 [1,6,8,0,3,0,5,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step136843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136844⟩, True.intro⟩, step136845⟩, True.intro⟩, step136846⟩, True.intro⟩, step136847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36244 : Forces 13 101 9 [1,6,8,0,3,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step76720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76721⟩, True.intro⟩, step76722⟩, True.intro⟩, step76723⟩, True.intro⟩, step76724⟩, step76725⟩, True.intro⟩
  decide +kernel

theorem step36245 : Forces 13 101 9 [1,6,0,8,3,0,5,0,4,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step76726 : Forces 13 101 10 [1,6,0,0,3,8,5,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step76727 : Forces 13 101 10 [1,6,9,0,3,8,5,0,4,0,0,2] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step76728 : Forces 13 101 10 [1,6,0,9,3,8,5,0,4,0,0,2] [] Required := by
  refine priced 9999 [(226,p 0x32c98a499310718830c4144a083c718838c2),(317,p 0x32c98a499290714830a41442083c718838c2),(271,p 0x1964a52442101c318818c2),(1041,p 0x64a52818c6)] ?_
  decide +kernel

theorem step76729 : Forces 13 101 10 [1,6,0,0,3,8,5,9,4,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step76730 : Forces 13 101 10 [1,6,0,0,3,8,5,0,4,9,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step76731 : Forces 13 101 10 [1,6,0,0,3,8,5,0,4,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36246 : Forces 13 101 9 [1,6,0,0,3,8,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step76726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76727⟩, step76728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76729⟩, True.intro⟩, step76730⟩, step76731⟩, True.intro⟩
  decide +kernel

theorem step36247 : Forces 13 101 9 [1,6,0,0,3,0,5,8,4,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step76732 : Forces 13 101 10 [1,6,0,0,3,0,5,0,4,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76733 : Forces 13 101 10 [1,6,9,0,3,0,5,0,4,8,0,2] [] Required := by
  refine priced 10003 [(667,p 0x3262d431692a520e4c831478a41852082902),(333,p 0xc98b50c5a4992838f1cc5162906),(667,p 0xc98b50c5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step76734 : Forces 13 101 10 [1,6,0,9,3,0,5,0,4,8,0,2] [] Required := by
  refine collision 3 5 8 10 12 ?_
  decide +kernel

theorem step76735 : Forces 13 101 10 [1,6,0,0,3,9,5,0,4,8,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step76736 : Forces 13 101 10 [1,6,0,0,3,0,5,9,4,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76737 : Forces 13 101 10 [1,6,0,0,3,0,5,0,4,8,9,2] [] Required := by
  refine priced 10001 [(667,p 0x54941c78e628d2c418820c2),(1333,p 0x54941c78e628d24318818c2)] ?_
  decide +kernel

theorem step36248 : Forces 13 101 9 [1,6,0,0,3,0,5,0,4,8,0,2] [] Required := by
  refine splitGap ?_ step76732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76733⟩, step76734⟩, True.intro⟩, step76735⟩, True.intro⟩, step76736⟩, True.intro⟩, True.intro⟩, step76737⟩, True.intro⟩
  decide +kernel

theorem step76738 : Forces 13 101 10 [1,6,0,0,3,0,5,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213545 : Forces 13 101 12 [1,6,9,0,3,0,5,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213546 : Forces 13 101 12 [1,6,9,11,3,0,5,0,4,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x32629264c41c99262873103186),(1,p 0x1931492a4a0e4483143988),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step213547 : Forces 13 101 12 [1,6,9,0,3,11,5,0,4,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step213548 : Forces 13 101 12 [1,6,9,0,3,0,5,11,4,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step213549 : Forces 13 101 12 [1,6,9,0,3,0,5,0,4,11,8,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step136848 : Forces 13 101 11 [1,6,9,0,3,0,5,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step213545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213546⟩, True.intro⟩, step213547⟩, True.intro⟩, step213548⟩, True.intro⟩, step213549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76739 : Forces 13 101 10 [1,6,9,0,3,0,5,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136848
  decide +kernel

theorem step213550 : Forces 13 101 12 [1,6,0,9,3,0,5,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213551 : Forces 13 101 12 [1,6,11,9,3,0,5,0,4,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x32629264c41c99262873103186),(1,p 0x1931492a4a0e4483143988),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step213552 : Forces 13 101 12 [1,6,0,9,3,11,5,0,4,0,8,2] [] Required := by
  refine priced 25 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step213553 : Forces 13 101 12 [1,6,0,9,3,0,5,11,4,0,8,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520528e4c9314398834518828c2),(541,p 0xc98a48c520528e4c931439882c518828c2),(270,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step378996 : Forces 13 101 14 [1,6,0,9,3,0,5,0,4,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378997 : Forces 13 101 14 [1,6,13,9,3,0,5,0,4,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step378998 : Forces 13 101 14 [1,6,0,9,3,13,5,0,4,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step378999 : Forces 13 101 14 [1,6,0,9,3,0,5,13,4,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step306226 : Forces 13 101 13 [1,6,0,9,3,0,5,0,4,11,8,2] [] Required := by
  refine splitGap ?_ step378996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378997⟩, True.intro⟩, True.intro⟩, step378998⟩, True.intro⟩, step378999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213554 : Forces 13 101 12 [1,6,0,9,3,0,5,0,4,11,8,2] [] Required := by
  refine advance 3 5 ?_ step306226
  decide +kernel

theorem step136849 : Forces 13 101 11 [1,6,0,9,3,0,5,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step213550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213551⟩, True.intro⟩, True.intro⟩, step213552⟩, True.intro⟩, step213553⟩, True.intro⟩, step213554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76740 : Forces 13 101 10 [1,6,0,9,3,0,5,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136849
  decide +kernel

theorem step213555 : Forces 13 101 12 [1,6,0,0,3,9,5,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step213556 : Forces 13 101 12 [1,6,11,0,3,9,5,0,4,0,8,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step213557 : Forces 13 101 12 [1,6,0,11,3,9,5,0,4,0,8,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step213558 : Forces 13 101 12 [1,6,0,0,3,9,5,11,4,0,8,2] [] Required := by
  refine priced 10006 [(127,p 0xc98a48c520628e314618a2954c818840c2),(126,p 0xc98a48c520628e314616a29344718838c2),(127,p 0x64c5246290314714a31344618830c2),(1266,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step213559 : Forces 13 101 12 [1,6,0,0,3,9,5,0,4,11,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(1667,p 0x2908)] ?_
  decide +kernel

theorem step136850 : Forces 13 101 11 [1,6,0,0,3,9,5,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step213555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213556⟩, step213557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213558⟩, True.intro⟩, step213559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76741 : Forces 13 101 10 [1,6,0,0,3,9,5,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136850
  decide +kernel

theorem step76742 : Forces 13 101 10 [1,6,0,0,3,0,5,9,4,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step76743 : Forces 13 101 10 [1,6,0,0,3,0,5,0,4,9,8,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d2c318818c2)] ?_
  decide +kernel

theorem step36249 : Forces 13 101 9 [1,6,0,0,3,0,5,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step76738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76739⟩, step76740⟩, True.intro⟩, step76741⟩, True.intro⟩, step76742⟩, True.intro⟩, step76743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16240 : Forces 13 101 8 [1,6,0,0,3,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step36243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36244⟩, step36245⟩, True.intro⟩, step36246⟩, True.intro⟩, step36247⟩, True.intro⟩, step36248⟩, step36249⟩, True.intro⟩
  decide +kernel

theorem step7467 : Forces 13 101 7 [1,6,0,0,3,0,5,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16240
  decide +kernel

theorem step16241 : Forces 13 101 8 [1,0,6,0,3,0,5,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step76744 : Forces 13 101 10 [1,7,6,0,3,0,5,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76745 : Forces 13 101 10 [1,7,6,9,3,0,5,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step76746 : Forces 13 101 10 [1,7,6,0,3,9,5,0,4,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step76747 : Forces 13 101 10 [1,7,6,0,3,0,5,9,4,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step76748 : Forces 13 101 10 [1,7,6,0,3,0,5,0,4,9,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step136851 : Forces 13 101 11 [1,7,6,0,3,0,5,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136852 : Forces 13 101 11 [1,7,6,10,3,0,5,0,4,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136853 : Forces 13 101 11 [1,7,6,0,3,10,5,0,4,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136854 : Forces 13 101 11 [1,7,6,0,3,0,5,10,4,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step136855 : Forces 13 101 11 [1,7,6,0,3,0,5,0,4,10,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step76749 : Forces 13 101 10 [1,7,6,0,3,0,5,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step136851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136852⟩, True.intro⟩, step136853⟩, True.intro⟩, step136854⟩, True.intro⟩, step136855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36250 : Forces 13 101 9 [1,7,6,0,3,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step76744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76745⟩, True.intro⟩, step76746⟩, True.intro⟩, step76747⟩, True.intro⟩, step76748⟩, step76749⟩, True.intro⟩
  decide +kernel

theorem step16242 : Forces 13 101 8 [1,7,6,0,3,0,5,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step36250
  decide +kernel

theorem step16243 : Forces 13 101 8 [1,0,6,7,3,0,5,0,4,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step16244 : Forces 13 101 8 [1,0,6,0,3,7,5,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16245 : Forces 13 101 8 [1,0,6,0,3,0,5,7,4,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step16246 : Forces 13 101 8 [1,0,6,0,3,0,5,0,4,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step36251 : Forces 13 101 9 [1,0,6,0,3,0,5,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step36252 : Forces 13 101 9 [1,8,6,0,3,0,5,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36253 : Forces 13 101 9 [1,0,6,8,3,0,5,0,4,0,7,2] [] Required := by
  refine priced 10004 [(385,p 0x19314932620e4c831441881cc3162882),(192,p 0xc98a495250722398a1cc4162882),(577,p 0xc98a495250722398a1cc4122082),(961,p 0xa1082)] ?_
  decide +kernel

theorem step36254 : Forces 13 101 9 [1,0,6,0,3,8,5,0,4,0,7,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492e520e250612828f1c83162882),(666,p 0x64c524992838b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step36255 : Forces 13 101 9 [1,0,6,0,3,0,5,8,4,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a40c51c99262911c83162882),(277,p 0x19314918a40c51c992628f1483122082),(1945,p 0xa1082)] ?_
  decide +kernel

theorem step36256 : Forces 13 101 9 [1,0,6,0,3,0,5,0,4,8,7,2] [] Required := by
  refine priced 10000 [(192,p 0x64c41c990628f1483162882),(770,p 0x54941c78e628f14830e1882),(256,p 0x4c841c78c628b14830e1882),(961,p 0x1321071e318a14840e1882),(257,p 0x14840a1082)] ?_
  decide +kernel

theorem step16247 : Forces 13 101 8 [1,0,6,0,3,0,5,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step36251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36252⟩, True.intro⟩, step36253⟩, True.intro⟩, step36254⟩, True.intro⟩, step36255⟩, True.intro⟩, step36256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7468 : Forces 13 101 7 [1,0,6,0,3,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step16241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16242⟩, True.intro⟩, step16243⟩, True.intro⟩, step16244⟩, True.intro⟩, step16245⟩, True.intro⟩, step16246⟩, step16247⟩, True.intro⟩
  decide +kernel

theorem step7469 : Forces 13 101 7 [1,0,0,6,3,0,5,0,4,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7470 : Forces 13 101 7 [1,0,0,0,3,6,5,0,4,0,0,2] [] Required := by
  refine priced 10001 [(216,p 0xcb2629264c41c620c31052679e3882),(431,p 0xcb2629254941c4a0c25051e6962882),(456,p 0x32c98a49321071a38e1882),(360,p 0x64a52838e1882)] ?_
  decide +kernel

theorem step7471 : Forces 13 101 7 [1,0,0,0,3,0,5,6,4,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7472 : Forces 13 101 7 [1,0,0,0,3,0,5,0,4,6,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step16248 : Forces 13 101 8 [1,0,0,0,3,0,5,0,4,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step16249 : Forces 13 101 8 [1,7,0,0,3,0,5,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step76750 : Forces 13 101 10 [1,0,7,0,3,0,5,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213560 : Forces 13 101 12 [1,9,7,0,3,0,5,0,4,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213561 : Forces 13 101 12 [1,9,7,11,3,0,5,0,4,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x32629264c41c99262873103186),(1,p 0x1931492a4a0e4483143988),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step213562 : Forces 13 101 12 [1,9,7,0,3,11,5,0,4,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step213563 : Forces 13 101 12 [1,9,7,0,3,0,5,11,4,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step213564 : Forces 13 101 12 [1,9,7,0,3,0,5,0,4,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step136856 : Forces 13 101 11 [1,9,7,0,3,0,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step213560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213561⟩, True.intro⟩, step213562⟩, True.intro⟩, step213563⟩, True.intro⟩, step213564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76751 : Forces 13 101 10 [1,9,7,0,3,0,5,0,4,0,6,2] [] Required := by
  refine advance 0 2 ?_ step136856
  decide +kernel

theorem step76752 : Forces 13 101 10 [1,0,7,9,3,0,5,0,4,0,6,2] [] Required := by
  refine priced 400 [(1,p 0x193149324a0e4c9314498820c31e3882),(28,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a495250726418a1cc4162882),(10,p 0xc98a493250722398a18c4162882),(2,p 0xc98a49325071e398a18c4162882),(10,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step76753 : Forces 13 101 10 [1,0,7,0,3,9,5,0,4,0,6,2] [] Required := by
  refine priced 10001 [(625,p 0x19314932520e250612828f1c83162882),(313,p 0x64c524992838d14830e1882),(312,p 0x64c524992838b10830e1882)] ?_
  decide +kernel

theorem step76754 : Forces 13 101 10 [1,0,7,0,3,0,5,9,4,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76755 : Forces 13 101 10 [1,0,7,0,3,0,5,0,4,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36257 : Forces 13 101 9 [1,0,7,0,3,0,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step76750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76751⟩, True.intro⟩, step76752⟩, True.intro⟩, step76753⟩, True.intro⟩, step76754⟩, True.intro⟩, step76755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16250 : Forces 13 101 8 [1,0,7,0,3,0,5,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36257
  decide +kernel

theorem step16251 : Forces 13 101 8 [1,0,0,7,3,0,5,0,4,0,6,2] [] Required := by
  refine priced 10000 [(186,p 0x32629264c41ca9262893107962882),(373,p 0x32629264941c99062873105962882),(124,p 0x32629254941c88e62873105962882),(373,p 0x32629254941c78e62873105922082),(124,p 0x3262924c941c78e62873105922082),(777,p 0xa1082)] ?_
  decide +kernel

theorem step16252 : Forces 13 101 8 [1,0,0,0,3,7,5,0,4,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x32629264c41c620c31052679e3882),(667,p 0xc98a49325071e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step16253 : Forces 13 101 8 [1,0,0,0,3,0,5,7,4,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x326292314818a39324c51e5962882),(166,p 0x326292314818a39324c51e5922082),(334,p 0x20c61248e1882),(333,p 0x1cc61238e1882),(500,p 0x1238a1082)] ?_
  decide +kernel

theorem step16254 : Forces 13 101 8 [1,0,0,0,3,0,5,0,4,7,6,2] [] Required := by
  refine priced 10003 [(380,p 0xc98839324c51e7962882),(126,p 0xa92838f1cc51e5962882),(633,p 0x992838f1cc51a58e1882),(507,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step7473 : Forces 13 101 7 [1,0,0,0,3,0,5,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step16248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16249⟩, step16250⟩, step16251⟩, True.intro⟩, step16252⟩, True.intro⟩, step16253⟩, True.intro⟩, step16254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2957 : Forces 13 101 6 [1,0,0,0,3,0,5,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7467⟩, step7468⟩, step7469⟩, True.intro⟩, step7470⟩, True.intro⟩, step7471⟩, True.intro⟩, step7472⟩, step7473⟩, True.intro⟩
  decide +kernel

theorem step2958 : Forces 13 101 6 [1,0,0,0,3,0,0,5,4,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x1964c524629055324c51e5962882),(527,p 0x1964c52462904d320c51a5962882),(175,p 0x62d634631438e1882)] ?_
  decide +kernel

theorem step2959 : Forces 13 101 6 [1,0,0,0,3,0,0,0,4,5,0,2] [] Required := by
  refine priced 10006 [(53,p 0x19316a18b49965528c51e79e3882),(158,p 0x19316a18b49955528c51e69a3082),(105,p 0x19316a18b49554f1cc51a5962882),(1105,p 0x19316a18b4954cf1cc51a58e1882),(158,p 0x19316a18b4954cf1cc51658e1882),(53,p 0x739c38a1082)] ?_
  decide +kernel

end Pure13L101
