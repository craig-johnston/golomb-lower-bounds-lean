import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7172 : Forces 14 118 9 [1,3,0,0,0,5,0,0,7,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa49cc44f34518828c2),(2,p 0x366b166ca524aa641cc3cd24418820c2),(2,p 0xd9ac58a5289a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7173 : Forces 14 118 9 [1,3,8,0,0,5,0,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(446,p 0x1b358b366a925d524e62678c41862083102),(45,p 0x1b358b366a925d324e61e68c41862083102),(45,p 0x1b358b2e5a924d320e61e58841842082102),(44,p 0x1b358b2e5a924d320e61a58841842082102),(90,p 0x1b358b2e52924d11ce61a58841842082102),(44,p 0x1b358b2e52924d11ce61a48841842082102),(1295,p 0x6cd62cb94a4934473986922106)] ?_
  decide +kernel

theorem step14881 : Forces 14 118 10 [1,3,0,8,0,5,0,0,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14882 : Forces 14 118 10 [1,3,9,8,0,5,0,0,7,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492ea9273111ca40c51852882942),(62,p 0xd9ac59b2d492a99073111ca40a51852882942),(27,p 0xd9ac59b2d492a990730f18a40a51852882942),(418,p 0x1b358b365a9255320e61e3148),(27,p 0x1b358b365a924d31ce61e3148),(10,p 0x6cd62c62944d11ce61a3148),(99,p 0x6cd62c5a944d11ce61a2948),(275,p 0x1b358b14a513447398314a),(89,p 0x6cd62c52944c839c314a),(10,p 0x6cd62c529444839c294a),(179,p 0x366b1644739c294a)] ?_
  decide +kernel

theorem step14883 : Forces 14 118 10 [1,3,0,8,9,5,0,0,7,0,6,0,2] [] Required := by
  refine priced 10006 [(313,p 0xd9ac59b35492ea92730839439c834618830c2),(312,p 0xd9ac59b35492ea92730839439c834518828c2),(313,p 0xd9ac59b35492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step14884 : Forces 14 118 10 [1,3,0,8,0,5,9,0,7,0,6,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step28064 : Forces 14 118 11 [1,3,0,8,0,5,0,9,7,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28065 : Forces 14 118 11 [1,3,10,8,0,5,0,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(593,p 0x6cd62cd9aa48b52099273111ca40a51852882942),(85,p 0x1b358b365a922d482649cc3c62902946),(169,p 0xd9ac59b2d4914a41324e61e3148),(170,p 0x6cd62cd96a49320e61e3148),(593,p 0x1b358b16a5111ce61a2948),(85,p 0xd9ac58739c294a)] ?_
  decide +kernel

theorem step28066 : Forces 14 118 11 [1,3,0,8,10,5,0,9,7,0,6,0,2] [] Required := by
  refine priced 10004 [(192,p 0x6cd62cd9aa48b520a92730839439c834618830c2),(577,p 0x6cd62cd9aa48b520a92730839439c834518828c2),(193,p 0x6cd62cd96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step28067 : Forces 14 118 11 [1,3,0,8,0,5,10,9,7,0,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x1b358b365a92294822394824418820c2),(625,p 0x1b358b36529229481e314824418820c2),(209,p 0x366b162d4a1e314824418820c2)] ?_
  decide +kernel

theorem step28068 : Forces 14 118 11 [1,3,0,8,0,5,0,9,7,10,6,0,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step28069 : Forces 14 118 11 [1,3,0,8,0,5,0,9,7,0,6,10,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step14885 : Forces 14 118 10 [1,3,0,8,0,5,0,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step28064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28065⟩, True.intro⟩, step28066⟩, True.intro⟩, step28067⟩, True.intro⟩, True.intro⟩, step28068⟩, True.intro⟩, step28069⟩, True.intro⟩
  decide +kernel

theorem step14886 : Forces 14 118 10 [1,3,0,8,0,5,0,0,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28070 : Forces 14 118 11 [1,3,0,8,0,5,0,0,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step28071 : Forces 14 118 11 [1,3,10,8,0,5,0,0,7,0,6,9,2] [] Required := by
  refine priced 4 [(1,p 0xb94a4933c7398314a),(1,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step28072 : Forces 14 118 11 [1,3,0,8,10,5,0,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step28073 : Forces 14 118 11 [1,3,0,8,0,5,10,0,7,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28074 : Forces 14 118 11 [1,3,0,8,0,5,0,10,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28075 : Forces 14 118 11 [1,3,0,8,0,5,0,0,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step14887 : Forces 14 118 10 [1,3,0,8,0,5,0,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step28070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28071⟩, True.intro⟩, step28072⟩, True.intro⟩, step28073⟩, step28074⟩, True.intro⟩, step28075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7174 : Forces 14 118 9 [1,3,0,8,0,5,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step14881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14882⟩, True.intro⟩, step14883⟩, True.intro⟩, step14884⟩, step14885⟩, True.intro⟩, step14886⟩, True.intro⟩, step14887⟩, True.intro⟩
  decide +kernel

theorem step7175 : Forces 14 118 9 [1,3,0,0,8,5,0,0,7,0,6,0,2] [] Required := by
  refine priced 10003 [(333,p 0x1b358b366a926d524e612728f34618830c2),(334,p 0x1b358b366a925d524e612728f34618830c2),(666,p 0x1b358b2e52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step14888 : Forces 14 118 10 [1,3,0,0,0,5,8,0,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14889 : Forces 14 118 10 [1,3,9,0,0,5,8,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step14890 : Forces 14 118 10 [1,3,0,9,0,5,8,0,7,0,6,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step14891 : Forces 14 118 10 [1,3,0,0,9,5,8,0,7,0,6,0,2] [] Required := by
  refine priced 9998 [(135,p 0xd9ac59b3549365a0e29061482933c718838c2),(203,p 0xd9ac59b35492e520e250612828f3c618830c2),(270,p 0xd9ac59b35492e520e250610828f34518828c2),(878,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step14892 : Forces 14 118 10 [1,3,0,0,0,5,8,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step14893 : Forces 14 118 10 [1,3,0,0,0,5,8,0,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c4a0c44f34518828c2),(2,p 0x6cd62c6b1454941c420c3cd24418820c2),(2,p 0x1b358b26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28076 : Forces 14 118 11 [1,3,0,0,0,5,8,0,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step28077 : Forces 14 118 11 [1,3,10,0,0,5,8,0,7,0,6,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step28078 : Forces 14 118 11 [1,3,0,10,0,5,8,0,7,0,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step28079 : Forces 14 118 11 [1,3,0,0,10,5,8,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step28080 : Forces 14 118 11 [1,3,0,0,0,5,8,10,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28081 : Forces 14 118 11 [1,3,0,0,0,5,8,0,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step14894 : Forces 14 118 10 [1,3,0,0,0,5,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step28076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28077⟩, step28078⟩, step28079⟩, True.intro⟩, True.intro⟩, step28080⟩, True.intro⟩, step28081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7176 : Forces 14 118 9 [1,3,0,0,0,5,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step14888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14889⟩, step14890⟩, step14891⟩, True.intro⟩, True.intro⟩, step14892⟩, True.intro⟩, step14893⟩, True.intro⟩, step14894⟩, True.intro⟩
  decide +kernel

theorem step14895 : Forces 14 118 10 [1,3,0,0,0,5,0,8,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14896 : Forces 14 118 10 [1,3,9,0,0,5,0,8,7,0,6,0,2] [] Required := by
  refine priced 10003 [(464,p 0xd9ac59b354918a41524e62678c41862083102),(33,p 0xd9ac59b354916a41324e62268c41862083102),(331,p 0x6cd62cb96a49320e61a58841842082102),(861,p 0x1b358b2e52924473986922106),(198,p 0x1b358b14a50f1ce61a2108)] ?_
  decide +kernel

theorem step28082 : Forces 14 118 11 [1,3,0,9,0,5,0,8,7,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28083 : Forces 14 118 11 [1,3,10,9,0,5,0,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(593,p 0x6cd62cd9aa48b52099273111ca40a51852882942),(85,p 0x1b358b365a922d482649cc3c62902946),(169,p 0xd9ac59b2d4914a41324e61e3148),(170,p 0x6cd62cd96a49320e61e3148),(593,p 0x1b358b16a5111ce61a2948),(85,p 0xd9ac58739c294a)] ?_
  decide +kernel

theorem step28084 : Forces 14 118 11 [1,3,0,9,10,5,0,8,7,0,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step28085 : Forces 14 118 11 [1,3,0,9,0,5,10,8,7,0,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step28086 : Forces 14 118 11 [1,3,0,9,0,5,0,8,7,10,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49524e622394834518828c2),(2,p 0x1b358b1ac51320e61e314824418820c2),(2,p 0x366b16447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step51694 : Forces 14 118 12 [1,3,0,9,0,5,0,8,7,0,6,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step51695 : Forces 14 118 12 [1,3,11,9,0,5,0,8,7,0,6,10,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step51696 : Forces 14 118 12 [1,3,0,9,11,5,0,8,7,0,6,10,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step51697 : Forces 14 118 12 [1,3,0,9,0,5,11,8,7,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step51698 : Forces 14 118 12 [1,3,0,9,0,5,0,8,7,11,6,10,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step28087 : Forces 14 118 11 [1,3,0,9,0,5,0,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step51694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51695⟩, True.intro⟩, step51696⟩, True.intro⟩, step51697⟩, True.intro⟩, True.intro⟩, step51698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14897 : Forces 14 118 10 [1,3,0,9,0,5,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step28082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28083⟩, True.intro⟩, step28084⟩, True.intro⟩, step28085⟩, True.intro⟩, True.intro⟩, step28086⟩, True.intro⟩, step28087⟩, True.intro⟩
  decide +kernel

theorem step14898 : Forces 14 118 10 [1,3,0,0,9,5,0,8,7,0,6,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step14899 : Forces 14 118 10 [1,3,0,0,0,5,9,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step14900 : Forces 14 118 10 [1,3,0,0,0,5,0,8,7,9,6,0,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step14901 : Forces 14 118 10 [1,3,0,0,0,5,0,8,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step7177 : Forces 14 118 9 [1,3,0,0,0,5,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step14895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14896⟩, step14897⟩, step14898⟩, True.intro⟩, step14899⟩, True.intro⟩, True.intro⟩, step14900⟩, True.intro⟩, step14901⟩, True.intro⟩
  decide +kernel

theorem step7178 : Forces 14 118 9 [1,3,0,0,0,5,0,0,7,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa49cc44f34518828c2),(2,p 0xd9ac58d628aa641cc3cd24418820c2),(2,p 0x6cd62c9a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14902 : Forces 14 118 10 [1,3,0,0,0,5,0,0,7,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step14903 : Forces 14 118 10 [1,3,9,0,0,5,0,0,7,0,6,8,2] [] Required := by
  refine priced 9998 [(175,p 0x366a925d324e62268c41862083102),(527,p 0x2e52924d11ce61a48841842082102),(1228,p 0xb94a4933c73986922106),(351,p 0x14a5133c73986922106),(1052,p 0x52944cf1ce61a2108),(176,p 0x529444f1ce6162108),(1403,p 0x14a5111ce7162108)] ?_
  decide +kernel

theorem step51699 : Forces 14 118 12 [1,3,0,9,0,5,0,0,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step51700 : Forces 14 118 12 [1,3,11,9,0,5,0,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step51701 : Forces 14 118 12 [1,3,0,9,11,5,0,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step51702 : Forces 14 118 12 [1,3,0,9,0,5,11,0,7,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step90629 : Forces 14 118 13 [1,3,0,9,0,5,0,11,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90630 : Forces 14 118 13 [1,3,12,9,0,5,0,11,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step90631 : Forces 14 118 13 [1,3,0,9,12,5,0,11,7,0,6,8,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step134745 : Forces 14 118 14 [1,3,0,9,0,5,12,11,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134746 : Forces 14 118 14 [1,3,13,9,0,5,12,11,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step134747 : Forces 14 118 14 [1,3,0,9,13,5,12,11,7,0,6,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step134748 : Forces 14 118 14 [1,3,0,9,0,5,12,11,7,13,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step90632 : Forces 14 118 13 [1,3,0,9,0,5,12,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step134745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134746⟩, True.intro⟩, step134747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90633 : Forces 14 118 13 [1,3,0,9,0,5,0,11,7,12,6,8,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step51703 : Forces 14 118 12 [1,3,0,9,0,5,0,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step90629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90630⟩, True.intro⟩, step90631⟩, True.intro⟩, step90632⟩, True.intro⟩, True.intro⟩, step90633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51704 : Forces 14 118 12 [1,3,0,9,0,5,0,0,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step28088 : Forces 14 118 11 [1,3,0,9,0,5,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step51699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51700⟩, True.intro⟩, step51701⟩, True.intro⟩, step51702⟩, step51703⟩, True.intro⟩, step51704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14904 : Forces 14 118 10 [1,3,0,9,0,5,0,0,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step28088
  decide +kernel

theorem step14905 : Forces 14 118 10 [1,3,0,0,9,5,0,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step14906 : Forces 14 118 10 [1,3,0,0,0,5,9,0,7,0,6,8,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step14907 : Forces 14 118 10 [1,3,0,0,0,5,0,9,7,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step14908 : Forces 14 118 10 [1,3,0,0,0,5,0,0,7,9,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step7179 : Forces 14 118 9 [1,3,0,0,0,5,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step14902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14903⟩, step14904⟩, step14905⟩, True.intro⟩, step14906⟩, step14907⟩, True.intro⟩, step14908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3135 : Forces 14 118 8 [1,3,0,0,0,5,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step7172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7173⟩, step7174⟩, step7175⟩, True.intro⟩, step7176⟩, step7177⟩, True.intro⟩, step7178⟩, True.intro⟩, step7179⟩, True.intro⟩
  decide +kernel

theorem step3136 : Forces 14 118 8 [1,3,0,0,0,5,0,0,0,7,6,0,2] [] Required := by
  refine priced 10004 [(455,p 0x366b16358a36baa49cc44f34518828c2),(568,p 0x366b16358a2eaa241cc3cd24418820c2),(341,p 0x366b16358a2eaa241cc3cd24318818c2),(227,p 0x1b358b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step7180 : Forces 14 118 9 [1,3,0,0,0,5,0,0,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step7181 : Forces 14 118 9 [1,3,8,0,0,5,0,0,0,0,6,7,2] [] Required := by
  refine priced 10001 [(741,p 0x6554d11ce61a48841842082102),(740,p 0x5d34d11ce61a48841842082102),(186,p 0x5d34cf1ce61a48841842082102),(1852,p 0x5d34cf1ce61a2108),(370,p 0x5534cf1ce61a2108),(370,p 0x154d31ce71a2108),(371,p 0x2a4a521ce71a2108),(370,p 0x1525291a2108)] ?_
  decide +kernel

theorem step28089 : Forces 14 118 11 [1,3,0,8,0,5,0,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step28090 : Forces 14 118 11 [1,3,10,8,0,5,0,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step28091 : Forces 14 118 11 [1,3,0,8,10,5,0,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step28092 : Forces 14 118 11 [1,3,0,8,0,5,10,0,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step51705 : Forces 14 118 12 [1,3,0,8,0,5,0,10,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51706 : Forces 14 118 12 [1,3,11,8,0,5,0,10,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90634 : Forces 14 118 13 [1,3,0,8,11,5,0,10,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step90635 : Forces 14 118 13 [1,3,12,8,11,5,0,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90636 : Forces 14 118 13 [1,3,0,8,11,5,12,10,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5024418820c2),(1666,p 0x2a4a52),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step161647 : Forces 14 118 15 [1,3,0,8,11,5,0,10,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161648 : Forces 14 118 15 [1,3,14,8,11,5,0,10,12,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step161649 : Forces 14 118 15 [1,3,0,8,11,5,14,10,12,0,6,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step161650 : Forces 14 118 15 [1,3,0,8,11,5,0,10,12,14,6,7,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step134749 : Forces 14 118 14 [1,3,0,8,11,5,0,10,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step161647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161649⟩, True.intro⟩, True.intro⟩, step161650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90637 : Forces 14 118 13 [1,3,0,8,11,5,0,10,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134749
  decide +kernel

theorem step90638 : Forces 14 118 13 [1,3,0,8,11,5,0,10,0,12,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e4a5044839839ca24418820c2),(833,p 0x25291e39cc)] ?_
  decide +kernel

theorem step51707 : Forces 14 118 12 [1,3,0,8,11,5,0,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step90634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90636⟩, True.intro⟩, step90637⟩, step90638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90639 : Forces 14 118 13 [1,3,0,8,0,5,11,10,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90640 : Forces 14 118 13 [1,3,12,8,0,5,11,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90641 : Forces 14 118 13 [1,3,0,8,12,5,11,10,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5024418820c2),(1666,p 0x2a4a52),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step161651 : Forces 14 118 15 [1,3,0,8,0,5,11,10,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161652 : Forces 14 118 15 [1,3,14,8,0,5,11,10,12,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step161653 : Forces 14 118 15 [1,3,0,8,14,5,11,10,12,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step161654 : Forces 14 118 15 [1,3,0,8,0,5,11,10,12,14,6,7,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step134750 : Forces 14 118 14 [1,3,0,8,0,5,11,10,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step161651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161652⟩, True.intro⟩, step161653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90642 : Forces 14 118 13 [1,3,0,8,0,5,11,10,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134750
  decide +kernel

theorem step90643 : Forces 14 118 13 [1,3,0,8,0,5,11,10,0,12,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step51708 : Forces 14 118 12 [1,3,0,8,0,5,11,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step90639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90640⟩, True.intro⟩, step90641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90642⟩, step90643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90644 : Forces 14 118 13 [1,3,0,8,0,5,0,10,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90645 : Forces 14 118 13 [1,3,12,8,0,5,0,10,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161655 : Forces 14 118 15 [1,3,0,8,12,5,0,10,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161656 : Forces 14 118 15 [1,3,14,8,12,5,0,10,11,0,6,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step181021 : Forces 14 118 17 [1,3,0,8,12,5,14,10,11,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181022 : Forces 14 118 17 [1,3,16,8,12,5,14,10,11,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step181023 : Forces 14 118 17 [1,3,0,8,12,5,14,10,11,16,6,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174132 : Forces 14 118 16 [1,3,0,8,12,5,14,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step181021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161657 : Forces 14 118 15 [1,3,0,8,12,5,14,10,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174132
  decide +kernel

theorem step161658 : Forces 14 118 15 [1,3,0,8,12,5,0,10,11,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step134751 : Forces 14 118 14 [1,3,0,8,12,5,0,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step161655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161657⟩, True.intro⟩, True.intro⟩, step161658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90646 : Forces 14 118 13 [1,3,0,8,12,5,0,10,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134751
  decide +kernel

theorem step161659 : Forces 14 118 15 [1,3,0,8,0,5,12,10,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161660 : Forces 14 118 15 [1,3,14,8,0,5,12,10,11,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step161661 : Forces 14 118 15 [1,3,0,8,14,5,12,10,11,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step161662 : Forces 14 118 15 [1,3,0,8,0,5,12,10,11,14,6,7,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step134752 : Forces 14 118 14 [1,3,0,8,0,5,12,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step161659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161660⟩, True.intro⟩, step161661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90647 : Forces 14 118 13 [1,3,0,8,0,5,12,10,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134752
  decide +kernel

theorem step90648 : Forces 14 118 13 [1,3,0,8,0,5,0,10,11,12,6,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51709 : Forces 14 118 12 [1,3,0,8,0,5,0,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step90644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90645⟩, True.intro⟩, step90646⟩, True.intro⟩, step90647⟩, True.intro⟩, True.intro⟩, step90648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51710 : Forces 14 118 12 [1,3,0,8,0,5,0,10,0,11,6,7,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941528e622414834618830c2),(555,p 0xb94941320e61e394824418820c2),(556,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step28093 : Forces 14 118 11 [1,3,0,8,0,5,0,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step51705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51706⟩, True.intro⟩, step51707⟩, True.intro⟩, step51708⟩, True.intro⟩, step51709⟩, step51710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51711 : Forces 14 118 12 [1,3,0,8,0,5,0,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step51712 : Forces 14 118 12 [1,3,11,8,0,5,0,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90649 : Forces 14 118 13 [1,3,0,8,11,5,0,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step90650 : Forces 14 118 13 [1,3,12,8,11,5,0,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90651 : Forces 14 118 13 [1,3,0,8,11,5,12,0,10,0,6,7,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa4972507128308414420834618830c2),(1667,p 0xa5284210)] ?_
  decide +kernel

theorem step161663 : Forces 14 118 15 [1,3,0,8,11,5,0,12,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161664 : Forces 14 118 15 [1,3,14,8,11,5,0,12,10,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step161665 : Forces 14 118 15 [1,3,0,8,11,5,14,12,10,0,6,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step161666 : Forces 14 118 15 [1,3,0,8,11,5,0,12,10,14,6,7,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step134753 : Forces 14 118 14 [1,3,0,8,11,5,0,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161665⟩, True.intro⟩, True.intro⟩, step161666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90652 : Forces 14 118 13 [1,3,0,8,11,5,0,12,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134753
  decide +kernel

theorem step90653 : Forces 14 118 13 [1,3,0,8,11,5,0,0,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step51713 : Forces 14 118 12 [1,3,0,8,11,5,0,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step90649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90651⟩, step90652⟩, True.intro⟩, step90653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90654 : Forces 14 118 13 [1,3,0,8,0,5,11,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90655 : Forces 14 118 13 [1,3,12,8,0,5,11,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90656 : Forces 14 118 13 [1,3,0,8,12,5,11,0,10,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step161667 : Forces 14 118 15 [1,3,0,8,0,5,11,12,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161668 : Forces 14 118 15 [1,3,14,8,0,5,11,12,10,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step161669 : Forces 14 118 15 [1,3,0,8,14,5,11,12,10,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step161670 : Forces 14 118 15 [1,3,0,8,0,5,11,12,10,14,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step134754 : Forces 14 118 14 [1,3,0,8,0,5,11,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161668⟩, True.intro⟩, step161669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90657 : Forces 14 118 13 [1,3,0,8,0,5,11,12,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134754
  decide +kernel

theorem step90658 : Forces 14 118 13 [1,3,0,8,0,5,11,0,10,12,6,7,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step51714 : Forces 14 118 12 [1,3,0,8,0,5,11,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step90654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90655⟩, True.intro⟩, step90656⟩, True.intro⟩, True.intro⟩, step90657⟩, True.intro⟩, step90658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90659 : Forces 14 118 13 [1,3,0,8,0,5,0,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90660 : Forces 14 118 13 [1,3,12,8,0,5,0,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161671 : Forces 14 118 15 [1,3,0,8,12,5,0,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161672 : Forces 14 118 15 [1,3,14,8,12,5,0,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step161673 : Forces 14 118 15 [1,3,0,8,12,5,14,11,10,0,6,7,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step161674 : Forces 14 118 15 [1,3,0,8,12,5,0,11,10,14,6,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step134755 : Forces 14 118 14 [1,3,0,8,12,5,0,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161673⟩, True.intro⟩, True.intro⟩, step161674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90661 : Forces 14 118 13 [1,3,0,8,12,5,0,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134755
  decide +kernel

theorem step161675 : Forces 14 118 15 [1,3,0,8,0,5,12,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161676 : Forces 14 118 15 [1,3,14,8,0,5,12,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step181024 : Forces 14 118 17 [1,3,0,8,14,5,12,11,10,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181025 : Forces 14 118 17 [1,3,16,8,14,5,12,11,10,0,6,7,2] [] Required := by
  refine collision 2 5 5 9 38 ?_
  decide +kernel

theorem step181026 : Forces 14 118 17 [1,3,0,8,14,5,12,11,10,16,6,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174133 : Forces 14 118 16 [1,3,0,8,14,5,12,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step181024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161677 : Forces 14 118 15 [1,3,0,8,14,5,12,11,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174133
  decide +kernel

theorem step161678 : Forces 14 118 15 [1,3,0,8,0,5,12,11,10,14,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step134756 : Forces 14 118 14 [1,3,0,8,0,5,12,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161676⟩, True.intro⟩, step161677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90662 : Forces 14 118 13 [1,3,0,8,0,5,12,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134756
  decide +kernel

theorem step90663 : Forces 14 118 13 [1,3,0,8,0,5,0,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51715 : Forces 14 118 12 [1,3,0,8,0,5,0,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step90659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90660⟩, True.intro⟩, step90661⟩, True.intro⟩, step90662⟩, True.intro⟩, True.intro⟩, step90663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51716 : Forces 14 118 12 [1,3,0,8,0,5,0,0,10,11,6,7,2] [] Required := by
  refine priced 16 [(1,p 0x5d524e622394834518828c2),(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step28094 : Forces 14 118 11 [1,3,0,8,0,5,0,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step51711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51712⟩, True.intro⟩, step51713⟩, True.intro⟩, step51714⟩, step51715⟩, True.intro⟩, step51716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28095 : Forces 14 118 11 [1,3,0,8,0,5,0,0,0,10,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1755120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step14909 : Forces 14 118 10 [1,3,0,8,0,5,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step28089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28090⟩, True.intro⟩, step28091⟩, True.intro⟩, step28092⟩, step28093⟩, step28094⟩, step28095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7182 : Forces 14 118 9 [1,3,0,8,0,5,0,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14909
  decide +kernel

theorem step7183 : Forces 14 118 9 [1,3,0,0,8,5,0,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step7184 : Forces 14 118 9 [1,3,0,0,0,5,8,0,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

end Pure14L118
