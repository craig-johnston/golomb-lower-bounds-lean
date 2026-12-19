import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39437 : Forces 14 118 11 [1,7,0,0,6,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75293 : Forces 14 118 12 [1,7,10,0,6,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75294 : Forces 14 118 12 [1,7,10,11,6,0,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step75295 : Forces 14 118 12 [1,7,10,0,6,11,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step122878 : Forces 14 118 13 [1,7,10,0,6,0,4,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122879 : Forces 14 118 13 [1,7,10,12,6,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step122880 : Forces 14 118 13 [1,7,10,0,6,12,4,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step155582 : Forces 14 118 14 [1,7,10,0,6,0,4,11,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155583 : Forces 14 118 14 [1,7,10,13,6,0,4,11,9,12,0,3,2] [] Required := by
  refine collision 1 5 6 10 36 ?_
  decide +kernel

theorem step155584 : Forces 14 118 14 [1,7,10,0,6,13,4,11,9,12,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step155585 : Forces 14 118 14 [1,7,10,0,6,0,4,11,9,12,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122881 : Forces 14 118 13 [1,7,10,0,6,0,4,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step155582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155583⟩, True.intro⟩, step155584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122882 : Forces 14 118 13 [1,7,10,0,6,0,4,11,9,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75296 : Forces 14 118 12 [1,7,10,0,6,0,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step122878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122879⟩, True.intro⟩, step122880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122881⟩, step122882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122883 : Forces 14 118 13 [1,7,10,0,6,0,4,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122884 : Forces 14 118 13 [1,7,10,12,6,0,4,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step122885 : Forces 14 118 13 [1,7,10,0,6,12,4,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step155586 : Forces 14 118 14 [1,7,10,0,6,0,4,12,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155587 : Forces 14 118 14 [1,7,10,13,6,0,4,12,9,11,0,3,2] [] Required := by
  refine collision 1 5 6 10 36 ?_
  decide +kernel

theorem step155588 : Forces 14 118 14 [1,7,10,0,6,13,4,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step155589 : Forces 14 118 14 [1,7,10,0,6,0,4,12,9,11,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122886 : Forces 14 118 13 [1,7,10,0,6,0,4,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step155586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155587⟩, True.intro⟩, step155588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122887 : Forces 14 118 13 [1,7,10,0,6,0,4,0,9,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75297 : Forces 14 118 12 [1,7,10,0,6,0,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step122883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122884⟩, True.intro⟩, step122885⟩, True.intro⟩, step122886⟩, True.intro⟩, True.intro⟩, step122887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122888 : Forces 14 118 13 [1,7,10,0,6,0,4,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step122889 : Forces 14 118 13 [1,7,10,12,6,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step122890 : Forces 14 118 13 [1,7,10,0,6,12,4,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step122891 : Forces 14 118 13 [1,7,10,0,6,0,4,12,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step122892 : Forces 14 118 13 [1,7,10,0,6,0,4,0,9,12,11,3,2] [] Required := by
  refine priced 5001 [(278,p 0x2a4a0e44731468a41852082902),(833,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step75298 : Forces 14 118 12 [1,7,10,0,6,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step122888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122889⟩, True.intro⟩, step122890⟩, True.intro⟩, step122891⟩, True.intro⟩, step122892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39438 : Forces 14 118 11 [1,7,10,0,6,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75294⟩, True.intro⟩, step75295⟩, True.intro⟩, step75296⟩, True.intro⟩, step75297⟩, step75298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39439 : Forces 14 118 11 [1,7,0,10,6,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x6db35492a520e4c831439882c518828c2),(555,p 0x6db31492a4a0e4c831439882c518828c2),(556,p 0xb5ac4210)] ?_
  decide +kernel

theorem step39440 : Forces 14 118 11 [1,7,0,0,6,10,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(769,p 0x6db35492a520e250612828f34518828c2),(193,p 0x1b6cb524990838b1c318818c2),(576,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step75299 : Forces 14 118 12 [1,7,0,0,6,0,4,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step75300 : Forces 14 118 12 [1,7,11,0,6,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step75301 : Forces 14 118 12 [1,7,0,11,6,0,4,10,9,0,0,3,2] [] Required := by
  refine priced 10002 [(161,p 0x36d9aa48a520528e4c931441882c518828c2),(807,p 0x36d9aa48a520528e4c831439882c518828c2),(322,p 0x1b294a1e318a24318818c2)] ?_
  decide +kernel

theorem step75302 : Forces 14 118 12 [1,7,0,0,6,11,4,10,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step75303 : Forces 14 118 12 [1,7,0,0,6,0,4,10,9,11,0,3,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a92628f2c518828c2),(556,p 0xd9ab50d5a4990628f2c518828c2),(370,p 0xd9ab50d5a4990628d2c418820c2)] ?_
  decide +kernel

theorem step75304 : Forces 14 118 12 [1,7,0,0,6,0,4,10,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39441 : Forces 14 118 11 [1,7,0,0,6,0,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75300⟩, step75301⟩, True.intro⟩, step75302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75303⟩, step75304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39442 : Forces 14 118 11 [1,7,0,0,6,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 5002 [(156,p 0x6cd5a86ad254a41c992628f2c518828c2),(313,p 0x6cd5a86ad254a41c990628f2c518828c2),(156,p 0x3662d44c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step75305 : Forces 14 118 12 [1,7,0,0,6,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step122893 : Forces 14 118 13 [1,7,11,0,6,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step122894 : Forces 14 118 13 [1,7,11,12,6,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122895 : Forces 14 118 13 [1,7,11,0,6,12,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step171226 : Forces 14 118 15 [1,7,11,0,6,0,4,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step171227 : Forces 14 118 15 [1,7,11,14,6,0,4,12,9,0,10,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step171228 : Forces 14 118 15 [1,7,11,0,6,14,4,12,9,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step171229 : Forces 14 118 15 [1,7,11,0,6,0,4,12,9,14,10,3,2] [] Required := by
  refine priced 20 [(2,p 0x4c831468a41852082902),(1,p 0x3c73142908)] ?_
  decide +kernel

theorem step155590 : Forces 14 118 14 [1,7,11,0,6,0,4,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step171226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171227⟩, True.intro⟩, step171228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122896 : Forces 14 118 13 [1,7,11,0,6,0,4,12,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155590
  decide +kernel

theorem step122897 : Forces 14 118 13 [1,7,11,0,6,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 5001 [(278,p 0x2a4a0e44731468a41852082902),(833,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step75306 : Forces 14 118 12 [1,7,11,0,6,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step122893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122894⟩, True.intro⟩, step122895⟩, True.intro⟩, step122896⟩, True.intro⟩, step122897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122898 : Forces 14 118 13 [1,7,0,11,6,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122899 : Forces 14 118 13 [1,7,12,11,6,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e4483143988),(526,p 0x14a51321071e318a),(1053,p 0x4210)] ?_
  decide +kernel

theorem step122900 : Forces 14 118 13 [1,7,0,11,6,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x529444841c18c6)] ?_
  decide +kernel

theorem step171230 : Forces 14 118 15 [1,7,0,11,6,0,4,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171231 : Forces 14 118 15 [1,7,14,11,6,0,4,12,9,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step171232 : Forces 14 118 15 [1,7,0,11,6,14,4,12,9,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa48b520528e34518828c2),(1,p 0x6cd524529034518828c2)] ?_
  decide +kernel

theorem step171233 : Forces 14 118 15 [1,7,0,11,6,0,4,12,9,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step155591 : Forces 14 118 14 [1,7,0,11,6,0,4,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step171230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171231⟩, True.intro⟩, True.intro⟩, step171232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122901 : Forces 14 118 13 [1,7,0,11,6,0,4,12,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155591
  decide +kernel

theorem step122902 : Forces 14 118 13 [1,7,0,11,6,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step75307 : Forces 14 118 12 [1,7,0,11,6,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step122898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122899⟩, True.intro⟩, True.intro⟩, step122900⟩, True.intro⟩, step122901⟩, True.intro⟩, step122902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75308 : Forces 14 118 12 [1,7,0,0,6,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step75309 : Forces 14 118 12 [1,7,0,0,6,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75310 : Forces 14 118 12 [1,7,0,0,6,0,4,0,9,11,10,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c990628f2c518828c2),(357,p 0x4c941c88e628b24418820c2),(358,p 0x4c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step39443 : Forces 14 118 11 [1,7,0,0,6,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step75305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75306⟩, step75307⟩, True.intro⟩, step75308⟩, True.intro⟩, step75309⟩, True.intro⟩, step75310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21174 : Forces 14 118 10 [1,7,0,0,6,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39438⟩, step39439⟩, True.intro⟩, step39440⟩, True.intro⟩, step39441⟩, True.intro⟩, step39442⟩, step39443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39444 : Forces 14 118 11 [1,7,0,0,6,0,4,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75311 : Forces 14 118 12 [1,7,10,0,6,0,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75312 : Forces 14 118 12 [1,7,10,11,6,0,4,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step75313 : Forces 14 118 12 [1,7,10,0,6,11,4,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step122903 : Forces 14 118 13 [1,7,10,0,6,0,4,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122904 : Forces 14 118 13 [1,7,10,12,6,0,4,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step122905 : Forces 14 118 13 [1,7,10,0,6,12,4,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step155592 : Forces 14 118 14 [1,7,10,0,6,0,4,11,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155593 : Forces 14 118 14 [1,7,10,13,6,0,4,11,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step155594 : Forces 14 118 14 [1,7,10,0,6,13,4,11,12,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step155595 : Forces 14 118 14 [1,7,10,0,6,0,4,11,12,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122906 : Forces 14 118 13 [1,7,10,0,6,0,4,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step155592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155593⟩, True.intro⟩, step155594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122907 : Forces 14 118 13 [1,7,10,0,6,0,4,11,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75314 : Forces 14 118 12 [1,7,10,0,6,0,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122904⟩, True.intro⟩, step122905⟩, True.intro⟩, True.intro⟩, step122906⟩, True.intro⟩, step122907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122908 : Forces 14 118 13 [1,7,10,0,6,0,4,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122909 : Forces 14 118 13 [1,7,10,12,6,0,4,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step122910 : Forces 14 118 13 [1,7,10,0,6,12,4,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step155596 : Forces 14 118 14 [1,7,10,0,6,0,4,12,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155597 : Forces 14 118 14 [1,7,10,13,6,0,4,12,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step155598 : Forces 14 118 14 [1,7,10,0,6,13,4,12,11,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step155599 : Forces 14 118 14 [1,7,10,0,6,0,4,12,11,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122911 : Forces 14 118 13 [1,7,10,0,6,0,4,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step155596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155597⟩, True.intro⟩, step155598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122912 : Forces 14 118 13 [1,7,10,0,6,0,4,0,11,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75315 : Forces 14 118 12 [1,7,10,0,6,0,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step122908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122909⟩, True.intro⟩, step122910⟩, True.intro⟩, step122911⟩, True.intro⟩, True.intro⟩, step122912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75316 : Forces 14 118 12 [1,7,10,0,6,0,4,0,0,9,11,3,2] [] Required := by
  refine priced 25 [(1,p 0xdaa520e44831478a41852082902),(1,p 0xaa64a0e44731458a41842082102),(3,p 0x2a992838f1cc5162106)] ?_
  decide +kernel

theorem step39445 : Forces 14 118 11 [1,7,10,0,6,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75312⟩, True.intro⟩, step75313⟩, True.intro⟩, step75314⟩, step75315⟩, True.intro⟩, step75316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39446 : Forces 14 118 11 [1,7,0,10,6,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step75317 : Forces 14 118 12 [1,7,0,0,6,10,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step122913 : Forces 14 118 13 [1,7,11,0,6,10,4,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122914 : Forces 14 118 13 [1,7,11,12,6,10,4,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122915 : Forces 14 118 13 [1,7,11,0,6,10,4,12,0,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step122916 : Forces 14 118 13 [1,7,11,0,6,10,4,0,12,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab495290712830941478c41852082902),(834,p 0x6ad644841c2108)] ?_
  decide +kernel

theorem step122917 : Forces 14 118 13 [1,7,11,0,6,10,4,0,0,9,12,3,2] [] Required := by
  refine priced 5002 [(278,p 0x6d5290712830841478e41852082902),(833,p 0xaa2420e2106122106)] ?_
  decide +kernel

theorem step75318 : Forces 14 118 12 [1,7,11,0,6,10,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122915⟩, step122916⟩, True.intro⟩, step122917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75319 : Forces 14 118 12 [1,7,0,11,6,10,4,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step75320 : Forces 14 118 12 [1,7,0,0,6,10,4,11,0,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step75321 : Forces 14 118 12 [1,7,0,0,6,10,4,0,11,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step75322 : Forces 14 118 12 [1,7,0,0,6,10,4,0,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step39447 : Forces 14 118 11 [1,7,0,0,6,10,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75318⟩, step75319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75320⟩, step75321⟩, True.intro⟩, step75322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75323 : Forces 14 118 12 [1,7,0,0,6,0,4,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122918 : Forces 14 118 13 [1,7,11,0,6,0,4,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122919 : Forces 14 118 13 [1,7,11,12,6,0,4,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122920 : Forces 14 118 13 [1,7,11,0,6,12,4,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step155600 : Forces 14 118 14 [1,7,11,0,6,0,4,10,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155601 : Forces 14 118 14 [1,7,11,13,6,0,4,10,12,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step155602 : Forces 14 118 14 [1,7,11,0,6,13,4,10,12,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step155603 : Forces 14 118 14 [1,7,11,0,6,0,4,10,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step122921 : Forces 14 118 13 [1,7,11,0,6,0,4,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step155600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155601⟩, True.intro⟩, step155602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122922 : Forces 14 118 13 [1,7,11,0,6,0,4,10,0,9,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x54a4a04a4e44731458a41842082102),(1,p 0x15252812938f1cc5162106)] ?_
  decide +kernel

theorem step75324 : Forces 14 118 12 [1,7,11,0,6,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step122918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122919⟩, True.intro⟩, step122920⟩, True.intro⟩, True.intro⟩, step122921⟩, True.intro⟩, step122922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75325 : Forces 14 118 12 [1,7,0,11,6,0,4,10,0,9,0,3,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46ca4a0524e4c831441882c518828c2),(577,p 0x366ad46ca4a0524e44831439882c518828c2),(192,p 0x366ad454a4a04a4e44831439882c418820c2)] ?_
  decide +kernel

theorem step75326 : Forces 14 118 12 [1,7,0,0,6,11,4,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930f2c418820c2),(278,p 0xd9ab515292812938d24418820c2),(556,p 0xd9ab515292812938b24318818c2),(277,p 0x18c6)] ?_
  decide +kernel

theorem step75327 : Forces 14 118 12 [1,7,0,0,6,0,4,10,11,9,0,3,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a92628f2c518828c2),(556,p 0xd9ab50d5a4990628f2c518828c2),(370,p 0xd9ab50d5a4990628d2c418820c2)] ?_
  decide +kernel

theorem step75328 : Forces 14 118 12 [1,7,0,0,6,0,4,10,0,9,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39448 : Forces 14 118 11 [1,7,0,0,6,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75324⟩, step75325⟩, True.intro⟩, step75326⟩, True.intro⟩, True.intro⟩, step75327⟩, True.intro⟩, step75328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75329 : Forces 14 118 12 [1,7,0,0,6,0,4,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75330 : Forces 14 118 12 [1,7,11,0,6,0,4,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step75331 : Forces 14 118 12 [1,7,0,11,6,0,4,0,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step75332 : Forces 14 118 12 [1,7,0,0,6,11,4,0,10,9,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e250610828f2c518828c2),(555,p 0x366ad435692a520e250610828f2c418820c2)] ?_
  decide +kernel

theorem step75333 : Forces 14 118 12 [1,7,0,0,6,0,4,11,10,9,0,3,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a92628f2c518828c2),(556,p 0xd9ab50d5a4990628f2c518828c2),(370,p 0xd9ab50d5a4990628d2c418820c2)] ?_
  decide +kernel

theorem step75334 : Forces 14 118 12 [1,7,0,0,6,0,4,0,10,9,11,3,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step39449 : Forces 14 118 11 [1,7,0,0,6,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step75329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75330⟩, step75331⟩, True.intro⟩, step75332⟩, True.intro⟩, step75333⟩, True.intro⟩, True.intro⟩, step75334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39450 : Forces 14 118 11 [1,7,0,0,6,0,4,0,0,9,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21175 : Forces 14 118 10 [1,7,0,0,6,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39445⟩, step39446⟩, True.intro⟩, step39447⟩, True.intro⟩, step39448⟩, step39449⟩, True.intro⟩, step39450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39451 : Forces 14 118 11 [1,7,0,0,6,0,4,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39452 : Forces 14 118 11 [1,7,10,0,6,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 16 [(2,p 0x36aa64a0e44731458a41842082102),(1,p 0xdaa992838f1cc5162106),(1,p 0xaa689083873182108)] ?_
  decide +kernel

theorem step39453 : Forces 14 118 11 [1,7,0,10,6,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0x36daa520e4c831439882c518828c2),(527,p 0x36caa4a0e44831439882c518828c2),(526,p 0xaa6890838731818c6),(526,p 0x264210)] ?_
  decide +kernel

theorem step39454 : Forces 14 118 11 [1,7,0,0,6,10,4,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step39455 : Forces 14 118 11 [1,7,0,0,6,0,4,10,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step75335 : Forces 14 118 12 [1,7,0,0,6,0,4,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step155604 : Forces 14 118 14 [1,7,11,0,6,0,4,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step155605 : Forces 14 118 14 [1,7,11,13,6,0,4,0,10,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step155606 : Forces 14 118 14 [1,7,11,0,6,13,4,0,10,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step179590 : Forces 14 118 16 [1,7,11,0,6,0,4,13,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step184271 : Forces 14 118 17 [1,7,11,15,6,0,4,13,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step184272 : Forces 14 118 17 [1,7,11,15,6,16,4,13,10,0,9,3,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step184273 : Forces 14 118 17 [1,7,11,15,6,0,4,13,10,16,9,3,2] [] Required := by
  refine collision 0 5 8 13 40 ?_
  decide +kernel

theorem step179591 : Forces 14 118 16 [1,7,11,15,6,0,4,13,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step184271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179592 : Forces 14 118 16 [1,7,11,0,6,15,4,13,10,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step179593 : Forces 14 118 16 [1,7,11,0,6,0,4,13,10,15,9,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step171234 : Forces 14 118 15 [1,7,11,0,6,0,4,13,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179591⟩, True.intro⟩, step179592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155607 : Forces 14 118 14 [1,7,11,0,6,0,4,13,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171234
  decide +kernel

theorem step155608 : Forces 14 118 14 [1,7,11,0,6,0,4,0,10,13,9,3,2] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e44831468a41852082902),(1333,p 0x990838f1cc5162106),(1333,p 0x4210)] ?_
  decide +kernel

theorem step122923 : Forces 14 118 13 [1,7,11,0,6,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step155604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155605⟩, True.intro⟩, step155606⟩, True.intro⟩, step155607⟩, True.intro⟩, step155608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75336 : Forces 14 118 12 [1,7,11,0,6,0,4,0,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step122923
  decide +kernel

theorem step155609 : Forces 14 118 14 [1,7,0,11,6,0,4,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step155610 : Forces 14 118 14 [1,7,13,11,6,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step155611 : Forces 14 118 14 [1,7,0,11,6,13,4,0,10,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step155612 : Forces 14 118 14 [1,7,0,11,6,0,4,13,10,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step155613 : Forces 14 118 14 [1,7,0,11,6,0,4,0,10,13,9,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step122924 : Forces 14 118 13 [1,7,0,11,6,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step155609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155610⟩, True.intro⟩, True.intro⟩, step155611⟩, True.intro⟩, step155612⟩, True.intro⟩, step155613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75337 : Forces 14 118 12 [1,7,0,11,6,0,4,0,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step122924
  decide +kernel

theorem step75338 : Forces 14 118 12 [1,7,0,0,6,11,4,0,10,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x14a51121071218c6),(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step155614 : Forces 14 118 14 [1,7,0,0,6,0,4,11,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step155615 : Forces 14 118 14 [1,7,13,0,6,0,4,11,10,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step184274 : Forces 14 118 17 [1,7,0,13,6,0,4,11,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step186138 : Forces 14 118 18 [1,7,16,13,6,0,4,11,10,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step186139 : Forces 14 118 18 [1,7,16,13,6,17,4,11,10,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step186140 : Forces 14 118 18 [1,7,16,13,6,0,4,11,10,17,9,3,2] [] Required := by
  refine collision 2 4 9 12 29 ?_
  decide +kernel

theorem step184275 : Forces 14 118 17 [1,7,16,13,6,0,4,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step186138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186141 : Forces 14 118 18 [1,7,0,13,6,16,4,11,10,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186142 : Forces 14 118 18 [1,7,17,13,6,16,4,11,10,0,9,3,2] [] Required := by
  refine collision 0 3 6 9 25 ?_
  decide +kernel

theorem step186143 : Forces 14 118 18 [1,7,0,13,6,16,4,11,10,17,9,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step184276 : Forces 14 118 17 [1,7,0,13,6,16,4,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step186141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184277 : Forces 14 118 17 [1,7,0,13,6,0,4,11,10,16,9,3,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step179594 : Forces 14 118 16 [1,7,0,13,6,0,4,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step184274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184275⟩, True.intro⟩, True.intro⟩, step184276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171235 : Forces 14 118 15 [1,7,0,13,6,0,4,11,10,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step179594
  decide +kernel

theorem step155616 : Forces 14 118 14 [1,7,0,13,6,0,4,11,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171235
  decide +kernel

theorem step155617 : Forces 14 118 14 [1,7,0,0,6,13,4,11,10,0,9,3,2] [] Required := by
  refine priced 11 [(2,p 0xd94a48d24318818c2),(1,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step155618 : Forces 14 118 14 [1,7,0,0,6,0,4,11,10,13,9,3,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step122925 : Forces 14 118 13 [1,7,0,0,6,0,4,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step155614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155615⟩, step155616⟩, True.intro⟩, step155617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75339 : Forces 14 118 12 [1,7,0,0,6,0,4,11,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step122925
  decide +kernel

theorem step75340 : Forces 14 118 12 [1,7,0,0,6,0,4,0,10,11,9,3,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step39456 : Forces 14 118 11 [1,7,0,0,6,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step75335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75336⟩, step75337⟩, True.intro⟩, step75338⟩, True.intro⟩, step75339⟩, True.intro⟩, step75340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39457 : Forces 14 118 11 [1,7,0,0,6,0,4,0,0,10,9,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21176 : Forces 14 118 10 [1,7,0,0,6,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step39451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39452⟩, step39453⟩, True.intro⟩, step39454⟩, True.intro⟩, step39455⟩, step39456⟩, step39457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
