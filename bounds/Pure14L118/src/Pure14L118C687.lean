import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10058 : Forces 14 118 9 [1,4,0,0,0,0,7,0,3,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524b94839344f34518828c2),(2,p 0x366b166ca524a9283913cd24418820c2),(2,p 0xd9ac58a528990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10059 : Forces 14 118 9 [1,4,8,0,0,0,7,0,3,0,6,0,2] [] Required := by
  refine priced 9999 [(112,p 0x1b358b366a925ca41c9a678c41852082902),(337,p 0x1b358b366a925ca41c9a268a41852082902),(1012,p 0x1b358b2e5a924c941c79e58841842082102),(337,p 0x6cd62cb94a49325071e6922106),(505,p 0x358c1e294a)] ?_
  decide +kernel

theorem step10060 : Forces 14 118 9 [1,4,0,8,0,0,7,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x1b358b366a925ca41c9a239482c518828c2),(666,p 0x1b358b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step10061 : Forces 14 118 9 [1,4,0,0,8,0,7,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x1b358b366a925ca41c992628f34518828c2),(222,p 0x1b358b2e5a924c941c78e628b2c418820c2),(444,p 0x1b358b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step19197 : Forces 14 118 10 [1,4,0,0,0,8,7,0,3,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19198 : Forces 14 118 10 [1,4,9,0,0,8,7,0,3,0,6,0,2] [] Required := by
  refine priced 10004 [(313,p 0xd9ac59b35492e520e25062678c41862083102),(312,p 0xd9ac59b35492a4a0e25061e68a41842082102),(625,p 0xd9ac5972d49264a0e21061e58841842082102),(625,p 0x1b358b2a529225081a2108)] ?_
  decide +kernel

theorem step19199 : Forces 14 118 10 [1,4,0,9,0,8,7,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(769,p 0xd9ac59b35492e520e250622394834518828c2),(193,p 0xd9ac5972d49264a0e25061e314824418820c2),(192,p 0xd9ac5972d49264a0e25061a294824418820c2)] ?_
  decide +kernel

theorem step19200 : Forces 14 118 10 [1,4,0,0,9,8,7,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(267,p 0xd9ac59b35492e520e250612828f3c618830c2),(533,p 0xd9ac59b35492e520e250612828f34518828c2),(400,p 0x366b165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step19201 : Forces 14 118 10 [1,4,0,0,0,8,7,9,3,0,6,0,2] [] Required := by
  refine priced 10000 [(261,p 0xd9ac59b35491aa40d51c5a8c4d33c618830c2),(87,p 0x6cd62cd9aa48b520528e4cf2c418820c2),(782,p 0x366b165cb52452903cd24418820c2),(435,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step19202 : Forces 14 118 10 [1,4,0,0,0,8,7,0,3,9,6,0,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step19203 : Forces 14 118 10 [1,4,0,0,0,8,7,0,3,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step10062 : Forces 14 118 9 [1,4,0,0,0,8,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step19197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19198⟩, step19199⟩, step19200⟩, True.intro⟩, True.intro⟩, step19201⟩, True.intro⟩, step19202⟩, True.intro⟩, step19203⟩, True.intro⟩
  decide +kernel

theorem step10063 : Forces 14 118 9 [1,4,0,0,0,0,7,8,3,0,6,0,2] [] Required := by
  refine priced 9999 [(342,p 0x1b358b366a92314816a3934cf34518828c2),(69,p 0x1b358b366a92314816a3934cf2c518828c2),(342,p 0x1b358b366a922d4814a39344f2c518828c2),(69,p 0x6cd62ca94a48f34b24418820c2),(685,p 0x1b358b14a50f3491c318818c2),(68,p 0x1b358b14a50f2c91c318818c2),(69,p 0xd9ac58d2c91c318818c2)] ?_
  decide +kernel

theorem step10064 : Forces 14 118 9 [1,4,0,0,0,0,7,0,3,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624b94839344f34518828c2),(2,p 0xd9ac58d628a9283913cd24418820c2),(2,p 0x6cd62c990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19204 : Forces 14 118 10 [1,4,0,0,0,0,7,0,3,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step19205 : Forces 14 118 10 [1,4,9,0,0,0,7,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step68601 : Forces 14 118 12 [1,4,0,9,0,0,7,0,3,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68602 : Forces 14 118 12 [1,4,11,9,0,0,7,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step114946 : Forces 14 118 13 [1,4,0,9,11,0,7,0,3,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step114947 : Forces 14 118 13 [1,4,12,9,11,0,7,0,3,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step151197 : Forces 14 118 14 [1,4,0,9,11,12,7,0,3,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151198 : Forces 14 118 14 [1,4,13,9,11,12,7,0,3,0,6,8,2] [] Required := by
  refine priced 10000 [(714,p 0x366a924c941c4a0c),(1429,p 0x172949264a0e)] ?_
  decide +kernel

theorem step151199 : Forces 14 118 14 [1,4,0,9,11,12,7,13,3,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step151200 : Forces 14 118 14 [1,4,0,9,11,12,7,0,3,13,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step114948 : Forces 14 118 13 [1,4,0,9,11,12,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step151197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151199⟩, True.intro⟩, step151200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114949 : Forces 14 118 13 [1,4,0,9,11,0,7,12,3,0,6,8,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48b520528e4c931439882c518828c2),(1,p 0x1529491e318a24318818c2)] ?_
  decide +kernel

theorem step114950 : Forces 14 118 13 [1,4,0,9,11,0,7,0,3,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68603 : Forces 14 118 12 [1,4,0,9,11,0,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step114946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114947⟩, True.intro⟩, True.intro⟩, step114948⟩, True.intro⟩, step114949⟩, True.intro⟩, step114950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114951 : Forces 14 118 13 [1,4,0,9,0,11,7,0,3,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114952 : Forces 14 118 13 [1,4,12,9,0,11,7,0,3,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step151201 : Forces 14 118 14 [1,4,0,9,12,11,7,0,3,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151202 : Forces 14 118 14 [1,4,13,9,12,11,7,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step151203 : Forces 14 118 14 [1,4,0,9,12,11,7,13,3,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step151204 : Forces 14 118 14 [1,4,0,9,12,11,7,0,3,13,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step114953 : Forces 14 118 13 [1,4,0,9,12,11,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step151201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151203⟩, True.intro⟩, step151204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151205 : Forces 14 118 14 [1,4,0,9,0,11,7,12,3,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151206 : Forces 14 118 14 [1,4,13,9,0,11,7,12,3,0,6,8,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step151207 : Forces 14 118 14 [1,4,0,9,13,11,7,12,3,0,6,8,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step151208 : Forces 14 118 14 [1,4,0,9,0,11,7,12,3,13,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step114954 : Forces 14 118 13 [1,4,0,9,0,11,7,12,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step151205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151206⟩, True.intro⟩, step151207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114955 : Forces 14 118 13 [1,4,0,9,0,11,7,0,3,12,6,8,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step68604 : Forces 14 118 12 [1,4,0,9,0,11,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step114951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114952⟩, True.intro⟩, step114953⟩, True.intro⟩, True.intro⟩, step114954⟩, True.intro⟩, step114955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68605 : Forces 14 118 12 [1,4,0,9,0,0,7,11,3,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step68606 : Forces 14 118 12 [1,4,0,9,0,0,7,0,3,11,6,8,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step36186 : Forces 14 118 11 [1,4,0,9,0,0,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step68601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68602⟩, True.intro⟩, step68603⟩, step68604⟩, True.intro⟩, step68605⟩, True.intro⟩, step68606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19206 : Forces 14 118 10 [1,4,0,9,0,0,7,0,3,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step36186
  decide +kernel

theorem step68607 : Forces 14 118 12 [1,4,0,0,9,0,7,0,3,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68608 : Forces 14 118 12 [1,4,11,0,9,0,7,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step114956 : Forces 14 118 13 [1,4,0,11,9,0,7,0,3,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step114957 : Forces 14 118 13 [1,4,12,11,9,0,7,0,3,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step114958 : Forces 14 118 13 [1,4,0,11,9,12,7,0,3,0,6,8,2] [] Required := by
  refine priced 10002 [(658,p 0x6cd524b9483894184a0a34518828c2),(263,p 0x6cd524a928389418420a34518828c2),(132,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step114959 : Forces 14 118 13 [1,4,0,11,9,0,7,12,3,0,6,8,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48b520528e4c931439882c518828c2),(1,p 0x1529491e318a24318818c2)] ?_
  decide +kernel

theorem step114960 : Forces 14 118 13 [1,4,0,11,9,0,7,0,3,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68609 : Forces 14 118 12 [1,4,0,11,9,0,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step114956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114957⟩, True.intro⟩, True.intro⟩, step114958⟩, True.intro⟩, step114959⟩, True.intro⟩, step114960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114961 : Forces 14 118 13 [1,4,0,0,9,11,7,0,3,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step114962 : Forces 14 118 13 [1,4,12,0,9,11,7,0,3,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step114963 : Forces 14 118 13 [1,4,0,12,9,11,7,0,3,0,6,8,2] [] Required := by
  refine priced 9998 [(635,p 0x6cd524b9483894184a0a34518828c2),(317,p 0x6cd524a928389418420a34518828c2),(159,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step114964 : Forces 14 118 13 [1,4,0,0,9,11,7,12,3,0,6,8,2] [] Required := by
  refine priced 16 [(1,p 0x366a92354816a39134518828c2),(1,p 0x14a50b1c318818c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step114965 : Forces 14 118 13 [1,4,0,0,9,11,7,0,3,12,6,8,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step68610 : Forces 14 118 12 [1,4,0,0,9,11,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step114961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114962⟩, step114963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114964⟩, True.intro⟩, step114965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68611 : Forces 14 118 12 [1,4,0,0,9,0,7,11,3,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step68612 : Forces 14 118 12 [1,4,0,0,9,0,7,0,3,11,6,8,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step36187 : Forces 14 118 11 [1,4,0,0,9,0,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step68607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68608⟩, step68609⟩, True.intro⟩, step68610⟩, True.intro⟩, step68611⟩, True.intro⟩, step68612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19207 : Forces 14 118 10 [1,4,0,0,9,0,7,0,3,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step36187
  decide +kernel

theorem step19208 : Forces 14 118 10 [1,4,0,0,0,9,7,0,3,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step19209 : Forces 14 118 10 [1,4,0,0,0,0,7,9,3,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step19210 : Forces 14 118 10 [1,4,0,0,0,0,7,0,3,9,6,8,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step10065 : Forces 14 118 9 [1,4,0,0,0,0,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step19204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19205⟩, step19206⟩, step19207⟩, step19208⟩, True.intro⟩, step19209⟩, True.intro⟩, step19210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4279 : Forces 14 118 8 [1,4,0,0,0,0,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step10058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10059⟩, step10060⟩, step10061⟩, step10062⟩, True.intro⟩, step10063⟩, True.intro⟩, step10064⟩, True.intro⟩, step10065⟩, True.intro⟩
  decide +kernel

theorem step4280 : Forces 14 118 8 [1,4,0,0,0,0,0,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(87,p 0x366b166cd5246a905534cf34618830c2),(533,p 0x366b166cd5246a905534cf34518828c2),(271,p 0x366b165cb52452904d33cd24418820c2),(78,p 0x366b165cb52452904d134b24418820c2),(97,p 0x1b358b2a52924cf34b24418820c2),(223,p 0x366b163cd2c91c318818c2),(281,p 0x6cd62c79a59218c6)] ?_
  decide +kernel

theorem step4281 : Forces 14 118 8 [1,4,0,0,0,0,0,0,3,7,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49755344f34518828c2),(2,p 0x1b358b1ac5154d13cd24418820c2),(2,p 0xd9ac59344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10066 : Forces 14 118 9 [1,4,0,0,0,0,0,0,3,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step10067 : Forces 14 118 9 [1,4,8,0,0,0,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step36188 : Forces 14 118 11 [1,4,0,8,0,0,0,0,3,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step36189 : Forces 14 118 11 [1,4,10,8,0,0,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step36190 : Forces 14 118 11 [1,4,0,8,10,0,0,0,3,0,6,7,2] [] Required := by
  refine priced 10004 [(244,p 0x366a925d54c9314398834518828c2),(244,p 0x366a925d54c8314398834518828c2),(244,p 0x366a925d34c8314398834518828c2),(244,p 0x366a925534c731439882c518828c2),(487,p 0x133c631818c6)] ?_
  decide +kernel

theorem step68613 : Forces 14 118 12 [1,4,0,8,0,10,0,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68614 : Forces 14 118 12 [1,4,11,8,0,10,0,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step68615 : Forces 14 118 12 [1,4,0,8,11,10,0,0,3,0,6,7,2] [] Required := by
  refine priced 20 [(2,p 0x1b35492e992730839439c834518828c2),(1,p 0x2639ce)] ?_
  decide +kernel

theorem step114966 : Forces 14 118 13 [1,4,0,8,0,10,11,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114967 : Forces 14 118 13 [1,4,12,8,0,10,11,0,3,0,6,7,2] [] Required := by
  refine priced 10001 [(588,p 0xd9aa495250712830f1ca40a51852882942),(1177,p 0x172d49264a0e21061e2948)] ?_
  decide +kernel

theorem step114968 : Forces 14 118 13 [1,4,0,8,12,10,11,0,3,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step114969 : Forces 14 118 13 [1,4,0,8,0,10,11,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114970 : Forces 14 118 13 [1,4,0,8,0,10,11,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68616 : Forces 14 118 12 [1,4,0,8,0,10,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step114966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114967⟩, True.intro⟩, step114968⟩, True.intro⟩, True.intro⟩, step114969⟩, True.intro⟩, step114970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68617 : Forces 14 118 12 [1,4,0,8,0,10,0,11,3,0,6,7,2] [] Required := by
  refine priced 10000 [(333,p 0x1b354916a41324e61e394834518828c2),(667,p 0x1b354916a41324e61e31482c418820c2),(2000,p 0xe738529418c6),(667,p 0x739c294a)] ?_
  decide +kernel

theorem step68618 : Forces 14 118 12 [1,4,0,8,0,10,0,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36191 : Forces 14 118 11 [1,4,0,8,0,10,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68614⟩, True.intro⟩, step68615⟩, True.intro⟩, step68616⟩, step68617⟩, True.intro⟩, step68618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68619 : Forces 14 118 12 [1,4,0,8,0,0,10,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68620 : Forces 14 118 12 [1,4,11,8,0,0,10,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step68621 : Forces 14 118 12 [1,4,0,8,11,0,10,0,3,0,6,7,2] [] Required := by
  refine priced 4999 [(345,p 0x1b35492e4a0e4c831439882c518828c2),(172,p 0x1b35492a4a0e4c731439882c518828c2),(345,p 0x12840631818c6)] ?_
  decide +kernel

theorem step114971 : Forces 14 118 13 [1,4,0,8,0,11,10,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114972 : Forces 14 118 13 [1,4,12,8,0,11,10,0,3,0,6,7,2] [] Required := by
  refine priced 10001 [(588,p 0xd9aa495250712830f1ca40a51852882942),(1177,p 0x172d49264a0e21061e2948)] ?_
  decide +kernel

theorem step114973 : Forces 14 118 13 [1,4,0,8,12,11,10,0,3,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step114974 : Forces 14 118 13 [1,4,0,8,0,11,10,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114975 : Forces 14 118 13 [1,4,0,8,0,11,10,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68622 : Forces 14 118 12 [1,4,0,8,0,11,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step114971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114972⟩, True.intro⟩, step114973⟩, True.intro⟩, True.intro⟩, step114974⟩, True.intro⟩, step114975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68623 : Forces 14 118 12 [1,4,0,8,0,0,10,11,3,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48b52099e39482c518828c2),(1,p 0x34529418c6)] ?_
  decide +kernel

theorem step68624 : Forces 14 118 12 [1,4,0,8,0,0,10,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36192 : Forces 14 118 11 [1,4,0,8,0,0,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68620⟩, True.intro⟩, step68621⟩, step68622⟩, True.intro⟩, step68623⟩, True.intro⟩, step68624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36193 : Forces 14 118 11 [1,4,0,8,0,0,0,10,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step36194 : Forces 14 118 11 [1,4,0,8,0,0,0,0,3,10,6,7,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19211 : Forces 14 118 10 [1,4,0,8,0,0,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step36188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36189⟩, True.intro⟩, step36190⟩, step36191⟩, step36192⟩, step36193⟩, True.intro⟩, step36194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10068 : Forces 14 118 9 [1,4,0,8,0,0,0,0,3,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step19211
  decide +kernel

theorem step36195 : Forces 14 118 11 [1,4,0,0,8,0,0,0,3,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step36196 : Forces 14 118 11 [1,4,10,0,8,0,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step36197 : Forces 14 118 11 [1,4,0,10,8,0,0,0,3,0,6,7,2] [] Required := by
  refine priced 10004 [(244,p 0x366a925d54c9314398834518828c2),(244,p 0x366a925d54c8314398834518828c2),(244,p 0x366a925d34c8314398834518828c2),(244,p 0x366a925534c731439882c518828c2),(487,p 0x133c631818c6)] ?_
  decide +kernel

theorem step68625 : Forces 14 118 12 [1,4,0,0,8,10,0,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step68626 : Forces 14 118 12 [1,4,11,0,8,10,0,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step68627 : Forces 14 118 12 [1,4,0,11,8,10,0,0,3,0,6,7,2] [] Required := by
  refine priced 20 [(2,p 0x1b35492e992730839439c834518828c2),(1,p 0x2639ce)] ?_
  decide +kernel

theorem step114976 : Forces 14 118 13 [1,4,0,0,8,10,11,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step114977 : Forces 14 118 13 [1,4,12,0,8,10,11,0,3,0,6,7,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa495250712830841478c41852082902),(333,p 0xa94a4894202908),(1667,p 0xa94a4894202108),(333,p 0x94202108)] ?_
  decide +kernel

theorem step114978 : Forces 14 118 13 [1,4,0,12,8,10,11,0,3,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step114979 : Forces 14 118 13 [1,4,0,0,8,10,11,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114980 : Forces 14 118 13 [1,4,0,0,8,10,11,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68628 : Forces 14 118 12 [1,4,0,0,8,10,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step114976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114977⟩, step114978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114979⟩, True.intro⟩, step114980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68629 : Forces 14 118 12 [1,4,0,0,8,10,0,11,3,0,6,7,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a0e73891c318818c2),(1482,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step68630 : Forces 14 118 12 [1,4,0,0,8,10,0,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step36198 : Forces 14 118 11 [1,4,0,0,8,10,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68626⟩, step68627⟩, True.intro⟩, True.intro⟩, step68628⟩, step68629⟩, True.intro⟩, step68630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68631 : Forces 14 118 12 [1,4,0,0,8,0,10,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68632 : Forces 14 118 12 [1,4,11,0,8,0,10,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114981 : Forces 14 118 13 [1,4,0,11,8,0,10,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step114982 : Forces 14 118 13 [1,4,12,11,8,0,10,0,3,0,6,7,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e4c73143988),(769,p 0xb94a49325071e398a),(385,p 0x2a52924c941c398c)] ?_
  decide +kernel

theorem step114983 : Forces 14 118 13 [1,4,0,11,8,12,10,0,3,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step114984 : Forces 14 118 13 [1,4,0,11,8,0,10,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114985 : Forces 14 118 13 [1,4,0,11,8,0,10,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68633 : Forces 14 118 12 [1,4,0,11,8,0,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step114981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114982⟩, True.intro⟩, True.intro⟩, step114983⟩, True.intro⟩, step114984⟩, True.intro⟩, step114985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114986 : Forces 14 118 13 [1,4,0,0,8,11,10,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step114987 : Forces 14 118 13 [1,4,12,0,8,11,10,0,3,0,6,7,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step114988 : Forces 14 118 13 [1,4,0,12,8,11,10,0,3,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step114989 : Forces 14 118 13 [1,4,0,0,8,11,10,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114990 : Forces 14 118 13 [1,4,0,0,8,11,10,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68634 : Forces 14 118 12 [1,4,0,0,8,11,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step114986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114987⟩, step114988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114989⟩, True.intro⟩, step114990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68635 : Forces 14 118 12 [1,4,0,0,8,0,10,11,3,0,6,7,2] [] Required := by
  refine priced 9997 [(714,p 0x1b35491aa40b51c992628f34518828c2),(357,p 0xc63091c318818c2),(1786,p 0x18c61218c6)] ?_
  decide +kernel

theorem step68636 : Forces 14 118 12 [1,4,0,0,8,0,10,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36199 : Forces 14 118 11 [1,4,0,0,8,0,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68632⟩, step68633⟩, True.intro⟩, step68634⟩, True.intro⟩, step68635⟩, True.intro⟩, step68636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36200 : Forces 14 118 11 [1,4,0,0,8,0,0,10,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step36201 : Forces 14 118 11 [1,4,0,0,8,0,0,0,3,10,6,7,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19212 : Forces 14 118 10 [1,4,0,0,8,0,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step36195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36196⟩, step36197⟩, True.intro⟩, step36198⟩, step36199⟩, step36200⟩, True.intro⟩, step36201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10069 : Forces 14 118 9 [1,4,0,0,8,0,0,0,3,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step19212
  decide +kernel

end Pure14L118
