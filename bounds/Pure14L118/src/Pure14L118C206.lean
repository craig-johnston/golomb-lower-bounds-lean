import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27598 : Forces 14 118 11 [1,3,0,0,5,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step51040 : Forces 14 118 12 [1,3,10,0,5,0,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step51041 : Forces 14 118 12 [1,3,10,11,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step89723 : Forces 14 118 13 [1,3,10,0,5,11,9,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step89724 : Forces 14 118 13 [1,3,10,12,5,11,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step89725 : Forces 14 118 13 [1,3,10,0,5,11,9,12,7,0,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354916a40a51c78c41862083102),(666,p 0x1b54a5242908),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step174007 : Forces 14 118 16 [1,3,10,0,5,11,9,0,7,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174008 : Forces 14 118 16 [1,3,10,15,5,11,9,0,7,12,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step174009 : Forces 14 118 16 [1,3,10,0,5,11,9,15,7,12,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ab50d5a478c41862083102),(3077,p 0x5ad6)] ?_
  decide +kernel

theorem step184989 : Forces 14 118 18 [1,3,10,0,5,11,9,0,7,12,15,6,2] [17] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step184990 : Forces 14 118 18 [1,3,10,17,5,11,9,0,7,12,15,6,2] [] Required := by
  refine collision 1 5 9 13 35 ?_
  decide +kernel

theorem step184991 : Forces 14 118 18 [1,3,10,0,5,11,9,17,7,12,15,6,2] [] Required := by
  refine collision 6 9 9 12 33 ?_
  decide +kernel

theorem step180961 : Forces 14 118 17 [1,3,10,0,5,11,9,0,7,12,15,6,2] [] Required := by
  refine splitGap ?_ step184989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174010 : Forces 14 118 16 [1,3,10,0,5,11,9,0,7,12,15,6,2] [] Required := by
  refine advance 4 6 ?_ step180961
  decide +kernel

theorem step161364 : Forces 14 118 15 [1,3,10,0,5,11,9,0,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step174007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174009⟩, True.intro⟩, True.intro⟩, step174010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134313 : Forces 14 118 14 [1,3,10,0,5,11,9,0,7,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161364
  decide +kernel

theorem step89726 : Forces 14 118 13 [1,3,10,0,5,11,9,0,7,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134313
  decide +kernel

theorem step89727 : Forces 14 118 13 [1,3,10,0,5,11,9,0,7,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step51042 : Forces 14 118 12 [1,3,10,0,5,11,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89725⟩, True.intro⟩, step89726⟩, step89727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89728 : Forces 14 118 13 [1,3,10,0,5,0,9,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89729 : Forces 14 118 13 [1,3,10,12,5,0,9,11,7,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step174011 : Forces 14 118 16 [1,3,10,0,5,12,9,11,7,0,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step174012 : Forces 14 118 16 [1,3,10,15,5,12,9,11,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step180962 : Forces 14 118 17 [1,3,10,0,5,12,9,11,7,15,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180963 : Forces 14 118 17 [1,3,10,16,5,12,9,11,7,15,0,6,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step180964 : Forces 14 118 17 [1,3,10,0,5,12,9,11,7,15,16,6,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step174013 : Forces 14 118 16 [1,3,10,0,5,12,9,11,7,15,0,6,2] [] Required := by
  refine splitGap ?_ step180962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174014 : Forces 14 118 16 [1,3,10,0,5,12,9,11,7,0,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step161365 : Forces 14 118 15 [1,3,10,0,5,12,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step174011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174013⟩, step174014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134314 : Forces 14 118 14 [1,3,10,0,5,12,9,11,7,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161365
  decide +kernel

theorem step89730 : Forces 14 118 13 [1,3,10,0,5,12,9,11,7,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134314
  decide +kernel

theorem step174015 : Forces 14 118 16 [1,3,10,0,5,0,9,11,7,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174016 : Forces 14 118 16 [1,3,10,15,5,0,9,11,7,12,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step174017 : Forces 14 118 16 [1,3,10,0,5,15,9,11,7,12,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step174018 : Forces 14 118 16 [1,3,10,0,5,0,9,11,7,12,15,6,2] [] Required := by
  refine collision 6 9 9 11 27 ?_
  decide +kernel

theorem step161366 : Forces 14 118 15 [1,3,10,0,5,0,9,11,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step174015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174016⟩, True.intro⟩, step174017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134315 : Forces 14 118 14 [1,3,10,0,5,0,9,11,7,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161366
  decide +kernel

theorem step89731 : Forces 14 118 13 [1,3,10,0,5,0,9,11,7,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134315
  decide +kernel

theorem step89732 : Forces 14 118 13 [1,3,10,0,5,0,9,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51043 : Forces 14 118 12 [1,3,10,0,5,0,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89729⟩, True.intro⟩, step89730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89731⟩, step89732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89733 : Forces 14 118 13 [1,3,10,0,5,0,9,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89734 : Forces 14 118 13 [1,3,10,12,5,0,9,0,7,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step174019 : Forces 14 118 16 [1,3,10,0,5,12,9,0,7,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174020 : Forces 14 118 16 [1,3,10,15,5,12,9,0,7,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step180965 : Forces 14 118 17 [1,3,10,0,5,12,9,15,7,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180966 : Forces 14 118 17 [1,3,10,16,5,12,9,15,7,11,0,6,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step180967 : Forces 14 118 17 [1,3,10,0,5,12,9,15,7,11,16,6,2] [] Required := by
  refine collision 6 8 10 13 24 ?_
  decide +kernel

theorem step174021 : Forces 14 118 16 [1,3,10,0,5,12,9,15,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step180965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174022 : Forces 14 118 16 [1,3,10,0,5,12,9,0,7,11,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step161367 : Forces 14 118 15 [1,3,10,0,5,12,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step174019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174021⟩, True.intro⟩, True.intro⟩, step174022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134316 : Forces 14 118 14 [1,3,10,0,5,12,9,0,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161367
  decide +kernel

theorem step89735 : Forces 14 118 13 [1,3,10,0,5,12,9,0,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134316
  decide +kernel

theorem step174023 : Forces 14 118 16 [1,3,10,0,5,0,9,12,7,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174024 : Forces 14 118 16 [1,3,10,15,5,0,9,12,7,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step180968 : Forces 14 118 17 [1,3,10,0,5,15,9,12,7,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180969 : Forces 14 118 17 [1,3,10,16,5,15,9,12,7,11,0,6,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step180970 : Forces 14 118 17 [1,3,10,0,5,15,9,12,7,11,16,6,2] [] Required := by
  refine collision 5 7 10 13 24 ?_
  decide +kernel

theorem step174025 : Forces 14 118 16 [1,3,10,0,5,15,9,12,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step180968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174026 : Forces 14 118 16 [1,3,10,0,5,0,9,12,7,11,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step161368 : Forces 14 118 15 [1,3,10,0,5,0,9,12,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step174023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174024⟩, True.intro⟩, step174025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134317 : Forces 14 118 14 [1,3,10,0,5,0,9,12,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161368
  decide +kernel

theorem step89736 : Forces 14 118 13 [1,3,10,0,5,0,9,12,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134317
  decide +kernel

theorem step89737 : Forces 14 118 13 [1,3,10,0,5,0,9,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51044 : Forces 14 118 12 [1,3,10,0,5,0,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step89733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89734⟩, True.intro⟩, step89735⟩, True.intro⟩, step89736⟩, True.intro⟩, True.intro⟩, step89737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89738 : Forces 14 118 13 [1,3,10,0,5,0,9,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step89739 : Forces 14 118 13 [1,3,10,12,5,0,9,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89740 : Forces 14 118 13 [1,3,10,0,5,12,9,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step89741 : Forces 14 118 13 [1,3,10,0,5,0,9,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step89742 : Forces 14 118 13 [1,3,10,0,5,0,9,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step51045 : Forces 14 118 12 [1,3,10,0,5,0,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step89738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89739⟩, True.intro⟩, step89740⟩, True.intro⟩, step89741⟩, True.intro⟩, step89742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27599 : Forces 14 118 11 [1,3,10,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51041⟩, True.intro⟩, step51042⟩, True.intro⟩, step51043⟩, True.intro⟩, step51044⟩, step51045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51046 : Forces 14 118 12 [1,3,0,10,5,0,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step51047 : Forces 14 118 12 [1,3,11,10,5,0,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step51048 : Forces 14 118 12 [1,3,0,10,5,11,9,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step89743 : Forces 14 118 13 [1,3,0,10,5,0,9,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step89744 : Forces 14 118 13 [1,3,12,10,5,0,9,11,7,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step89745 : Forces 14 118 13 [1,3,0,10,5,12,9,11,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step89746 : Forces 14 118 13 [1,3,0,10,5,0,9,11,7,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89747 : Forces 14 118 13 [1,3,0,10,5,0,9,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51049 : Forces 14 118 12 [1,3,0,10,5,0,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89744⟩, True.intro⟩, True.intro⟩, step89745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89746⟩, step89747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51050 : Forces 14 118 12 [1,3,0,10,5,0,9,0,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step89748 : Forces 14 118 13 [1,3,0,10,5,0,9,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step89749 : Forces 14 118 13 [1,3,12,10,5,0,9,0,7,0,11,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step89750 : Forces 14 118 13 [1,3,0,10,5,12,9,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step89751 : Forces 14 118 13 [1,3,0,10,5,0,9,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step89752 : Forces 14 118 13 [1,3,0,10,5,0,9,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step51051 : Forces 14 118 12 [1,3,0,10,5,0,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step89748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89749⟩, True.intro⟩, True.intro⟩, step89750⟩, True.intro⟩, step89751⟩, True.intro⟩, step89752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27600 : Forces 14 118 11 [1,3,0,10,5,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51047⟩, True.intro⟩, True.intro⟩, step51048⟩, True.intro⟩, step51049⟩, True.intro⟩, step51050⟩, step51051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51052 : Forces 14 118 12 [1,3,0,0,5,10,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step51053 : Forces 14 118 12 [1,3,11,0,5,10,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51054 : Forces 14 118 12 [1,3,0,11,5,10,9,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step51055 : Forces 14 118 12 [1,3,0,0,5,10,9,11,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step89753 : Forces 14 118 13 [1,3,0,0,5,10,9,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89754 : Forces 14 118 13 [1,3,12,0,5,10,9,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89755 : Forces 14 118 13 [1,3,0,12,5,10,9,0,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step89756 : Forces 14 118 13 [1,3,0,0,5,10,9,12,7,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step89757 : Forces 14 118 13 [1,3,0,0,5,10,9,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51056 : Forces 14 118 12 [1,3,0,0,5,10,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step89753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89754⟩, step89755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89756⟩, True.intro⟩, True.intro⟩, step89757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51057 : Forces 14 118 12 [1,3,0,0,5,10,9,0,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27601 : Forces 14 118 11 [1,3,0,0,5,10,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51053⟩, step51054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51055⟩, True.intro⟩, step51056⟩, step51057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51058 : Forces 14 118 12 [1,3,0,0,5,0,9,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step89758 : Forces 14 118 13 [1,3,11,0,5,0,9,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89759 : Forces 14 118 13 [1,3,11,12,5,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step89760 : Forces 14 118 13 [1,3,11,0,5,12,9,10,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step89761 : Forces 14 118 13 [1,3,11,0,5,0,9,10,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step134318 : Forces 14 118 14 [1,3,11,0,5,0,9,10,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step134319 : Forces 14 118 14 [1,3,11,13,5,0,9,10,7,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step134320 : Forces 14 118 14 [1,3,11,0,5,13,9,10,7,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step134321 : Forces 14 118 14 [1,3,11,0,5,0,9,10,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step89762 : Forces 14 118 13 [1,3,11,0,5,0,9,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step134318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134319⟩, True.intro⟩, step134320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51059 : Forces 14 118 12 [1,3,11,0,5,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89759⟩, True.intro⟩, step89760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89761⟩, step89762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89763 : Forces 14 118 13 [1,3,0,11,5,0,9,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step89764 : Forces 14 118 13 [1,3,12,11,5,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step89765 : Forces 14 118 13 [1,3,0,11,5,12,9,10,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step89766 : Forces 14 118 13 [1,3,0,11,5,0,9,10,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step134322 : Forces 14 118 14 [1,3,0,11,5,0,9,10,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step134323 : Forces 14 118 14 [1,3,13,11,5,0,9,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step134324 : Forces 14 118 14 [1,3,0,11,5,13,9,10,7,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step134325 : Forces 14 118 14 [1,3,0,11,5,0,9,10,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step89767 : Forces 14 118 13 [1,3,0,11,5,0,9,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step134322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134323⟩, True.intro⟩, True.intro⟩, step134324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51060 : Forces 14 118 12 [1,3,0,11,5,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89764⟩, True.intro⟩, True.intro⟩, step89765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89766⟩, step89767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51061 : Forces 14 118 12 [1,3,0,0,5,11,9,10,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step51062 : Forces 14 118 12 [1,3,0,0,5,0,9,10,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step51063 : Forces 14 118 12 [1,3,0,0,5,0,9,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step27602 : Forces 14 118 11 [1,3,0,0,5,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51059⟩, step51060⟩, True.intro⟩, step51061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51062⟩, step51063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51064 : Forces 14 118 12 [1,3,0,0,5,0,9,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89768 : Forces 14 118 13 [1,3,11,0,5,0,9,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89769 : Forces 14 118 13 [1,3,11,12,5,0,9,0,7,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89770 : Forces 14 118 13 [1,3,11,0,5,12,9,0,7,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step134326 : Forces 14 118 14 [1,3,11,0,5,0,9,12,7,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134327 : Forces 14 118 14 [1,3,11,13,5,0,9,12,7,10,0,6,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step180971 : Forces 14 118 17 [1,3,11,0,5,13,9,12,7,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180972 : Forces 14 118 17 [1,3,11,16,5,13,9,12,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step180973 : Forces 14 118 17 [1,3,11,0,5,13,9,12,7,10,16,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step174027 : Forces 14 118 16 [1,3,11,0,5,13,9,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step180971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161369 : Forces 14 118 15 [1,3,11,0,5,13,9,12,7,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step174027
  decide +kernel

theorem step134328 : Forces 14 118 14 [1,3,11,0,5,13,9,12,7,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161369
  decide +kernel

theorem step134329 : Forces 14 118 14 [1,3,11,0,5,0,9,12,7,10,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89771 : Forces 14 118 13 [1,3,11,0,5,0,9,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step134326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134327⟩, True.intro⟩, step134328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89772 : Forces 14 118 13 [1,3,11,0,5,0,9,0,7,10,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a520e44831468a41852082902),(1,p 0x4a103c63142108)] ?_
  decide +kernel

theorem step51065 : Forces 14 118 12 [1,3,11,0,5,0,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step89768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89769⟩, True.intro⟩, step89770⟩, True.intro⟩, step89771⟩, True.intro⟩, True.intro⟩, step89772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51066 : Forces 14 118 12 [1,3,0,11,5,0,9,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step89773 : Forces 14 118 13 [1,3,0,0,5,11,9,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89774 : Forces 14 118 13 [1,3,12,0,5,11,9,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step89775 : Forces 14 118 13 [1,3,0,12,5,11,9,0,7,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89776 : Forces 14 118 13 [1,3,0,0,5,11,9,12,7,10,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad4356916b40f34518828c2),(217,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step89777 : Forces 14 118 13 [1,3,0,0,5,11,9,0,7,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step51067 : Forces 14 118 12 [1,3,0,0,5,11,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step89773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89774⟩, step89775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89776⟩, True.intro⟩, True.intro⟩, step89777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51068 : Forces 14 118 12 [1,3,0,0,5,0,9,11,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step51069 : Forces 14 118 12 [1,3,0,0,5,0,9,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step27603 : Forces 14 118 11 [1,3,0,0,5,0,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step51064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51065⟩, step51066⟩, True.intro⟩, step51067⟩, True.intro⟩, step51068⟩, True.intro⟩, True.intro⟩, step51069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51070 : Forces 14 118 12 [1,3,0,0,5,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89778 : Forces 14 118 13 [1,3,11,0,5,0,9,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step89779 : Forces 14 118 13 [1,3,11,12,5,0,9,0,7,0,10,6,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step89780 : Forces 14 118 13 [1,3,11,0,5,12,9,0,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step134330 : Forces 14 118 14 [1,3,11,0,5,0,9,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step134331 : Forces 14 118 14 [1,3,11,13,5,0,9,12,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step134332 : Forces 14 118 14 [1,3,11,0,5,13,9,12,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step134333 : Forces 14 118 14 [1,3,11,0,5,0,9,12,7,13,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x44831468a41852082902),(1,p 0x3c63142108)] ?_
  decide +kernel

theorem step89781 : Forces 14 118 13 [1,3,11,0,5,0,9,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step134330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134331⟩, True.intro⟩, step134332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89782 : Forces 14 118 13 [1,3,11,0,5,0,9,0,7,12,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a520e44831468a41852082902),(1,p 0x4a103c63142108)] ?_
  decide +kernel

theorem step51071 : Forces 14 118 12 [1,3,11,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step89778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89779⟩, True.intro⟩, step89780⟩, True.intro⟩, step89781⟩, True.intro⟩, step89782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51072 : Forces 14 118 12 [1,3,0,11,5,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step51073 : Forces 14 118 12 [1,3,0,0,5,11,9,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step51074 : Forces 14 118 12 [1,3,0,0,5,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step51075 : Forces 14 118 12 [1,3,0,0,5,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step27604 : Forces 14 118 11 [1,3,0,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step51070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51071⟩, step51072⟩, True.intro⟩, step51073⟩, True.intro⟩, step51074⟩, True.intro⟩, step51075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14451 : Forces 14 118 10 [1,3,0,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step27598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27599⟩, step27600⟩, True.intro⟩, step27601⟩, True.intro⟩, step27602⟩, True.intro⟩, step27603⟩, step27604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27605 : Forces 14 118 11 [1,3,0,0,5,0,0,9,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step51076 : Forces 14 118 12 [1,3,10,0,5,0,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step51077 : Forces 14 118 12 [1,3,10,11,5,0,0,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step51078 : Forces 14 118 12 [1,3,10,0,5,11,0,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step89783 : Forces 14 118 13 [1,3,10,0,5,0,11,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89784 : Forces 14 118 13 [1,3,10,12,5,0,11,9,7,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step89785 : Forces 14 118 13 [1,3,10,0,5,12,11,9,7,0,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354916a40a51c78c41862083102),(666,p 0x1b54a5242908),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step174028 : Forces 14 118 16 [1,3,10,0,5,0,11,9,7,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174029 : Forces 14 118 16 [1,3,10,15,5,0,11,9,7,12,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step174030 : Forces 14 118 16 [1,3,10,0,5,15,11,9,7,12,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step174031 : Forces 14 118 16 [1,3,10,0,5,0,11,9,7,12,15,6,2] [] Required := by
  refine collision 6 9 9 11 27 ?_
  decide +kernel

theorem step161370 : Forces 14 118 15 [1,3,10,0,5,0,11,9,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step174028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174029⟩, True.intro⟩, step174030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134334 : Forces 14 118 14 [1,3,10,0,5,0,11,9,7,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161370
  decide +kernel

theorem step89786 : Forces 14 118 13 [1,3,10,0,5,0,11,9,7,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134334
  decide +kernel

theorem step89787 : Forces 14 118 13 [1,3,10,0,5,0,11,9,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51079 : Forces 14 118 12 [1,3,10,0,5,0,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89784⟩, True.intro⟩, step89785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89786⟩, step89787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89788 : Forces 14 118 13 [1,3,10,0,5,0,0,9,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step89789 : Forces 14 118 13 [1,3,10,12,5,0,0,9,7,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 27 ?_
  decide +kernel

theorem step89790 : Forces 14 118 13 [1,3,10,0,5,12,0,9,7,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step174032 : Forces 14 118 16 [1,3,10,0,5,0,12,9,7,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174033 : Forces 14 118 16 [1,3,10,15,5,0,12,9,7,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step174034 : Forces 14 118 16 [1,3,10,0,5,15,12,9,7,11,0,6,2] [] Required := by
  refine collision 5 7 7 10 27 ?_
  decide +kernel

theorem step174035 : Forces 14 118 16 [1,3,10,0,5,0,12,9,7,11,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step161371 : Forces 14 118 15 [1,3,10,0,5,0,12,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step174032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174033⟩, True.intro⟩, step174034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134335 : Forces 14 118 14 [1,3,10,0,5,0,12,9,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161371
  decide +kernel

theorem step89791 : Forces 14 118 13 [1,3,10,0,5,0,12,9,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134335
  decide +kernel

theorem step89792 : Forces 14 118 13 [1,3,10,0,5,0,0,9,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51080 : Forces 14 118 12 [1,3,10,0,5,0,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step89788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89789⟩, True.intro⟩, step89790⟩, step89791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51081 : Forces 14 118 12 [1,3,10,0,5,0,0,9,7,0,11,6,2] [] Required := by
  refine priced 9996 [(175,p 0x1b35491aa4154c931478c41862083102),(351,p 0x1b35491aa4154c831468a41852082902),(351,p 0xb94a4913463142908),(1755,p 0x14a5113463142908),(350,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step27606 : Forces 14 118 11 [1,3,10,0,5,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51077⟩, True.intro⟩, step51078⟩, step51079⟩, True.intro⟩, True.intro⟩, step51080⟩, step51081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51082 : Forces 14 118 12 [1,3,0,10,5,0,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step51083 : Forces 14 118 12 [1,3,11,10,5,0,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step51084 : Forces 14 118 12 [1,3,0,10,5,11,0,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step89793 : Forces 14 118 13 [1,3,0,10,5,0,11,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step89794 : Forces 14 118 13 [1,3,12,10,5,0,11,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89795 : Forces 14 118 13 [1,3,0,10,5,12,11,9,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step89796 : Forces 14 118 13 [1,3,0,10,5,0,11,9,7,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89797 : Forces 14 118 13 [1,3,0,10,5,0,11,9,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51085 : Forces 14 118 12 [1,3,0,10,5,0,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89794⟩, True.intro⟩, True.intro⟩, step89795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89796⟩, step89797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51086 : Forces 14 118 12 [1,3,0,10,5,0,0,9,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step89798 : Forces 14 118 13 [1,3,0,10,5,0,0,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step89799 : Forces 14 118 13 [1,3,12,10,5,0,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89800 : Forces 14 118 13 [1,3,0,10,5,12,0,9,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step134336 : Forces 14 118 14 [1,3,0,10,5,0,12,9,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step134337 : Forces 14 118 14 [1,3,13,10,5,0,12,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134338 : Forces 14 118 14 [1,3,0,10,5,13,12,9,7,0,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step134339 : Forces 14 118 14 [1,3,0,10,5,0,12,9,7,13,11,6,2] [] Required := by
  refine priced 10000 [(513,p 0x4c831441882c518828c2),(256,p 0x44831431882c418820c2),(513,p 0x44731431882c418820c2)] ?_
  decide +kernel

theorem step89801 : Forces 14 118 13 [1,3,0,10,5,0,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step134336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134337⟩, True.intro⟩, True.intro⟩, step134338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89802 : Forces 14 118 13 [1,3,0,10,5,0,0,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step51087 : Forces 14 118 12 [1,3,0,10,5,0,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step89798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89799⟩, True.intro⟩, True.intro⟩, step89800⟩, step89801⟩, True.intro⟩, True.intro⟩, step89802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27607 : Forces 14 118 11 [1,3,0,10,5,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51083⟩, True.intro⟩, True.intro⟩, step51084⟩, step51085⟩, True.intro⟩, True.intro⟩, step51086⟩, step51087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51088 : Forces 14 118 12 [1,3,0,0,5,10,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step51089 : Forces 14 118 12 [1,3,11,0,5,10,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51090 : Forces 14 118 12 [1,3,0,11,5,10,0,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step89803 : Forces 14 118 13 [1,3,0,0,5,10,11,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step89804 : Forces 14 118 13 [1,3,12,0,5,10,11,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89805 : Forces 14 118 13 [1,3,0,12,5,10,11,9,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step89806 : Forces 14 118 13 [1,3,0,0,5,10,11,9,7,12,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step89807 : Forces 14 118 13 [1,3,0,0,5,10,11,9,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51091 : Forces 14 118 12 [1,3,0,0,5,10,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89804⟩, step89805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89806⟩, step89807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51092 : Forces 14 118 12 [1,3,0,0,5,10,0,9,7,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step89808 : Forces 14 118 13 [1,3,0,0,5,10,0,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step89809 : Forces 14 118 13 [1,3,12,0,5,10,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step89810 : Forces 14 118 13 [1,3,0,12,5,10,0,9,7,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step134340 : Forces 14 118 14 [1,3,0,0,5,10,12,9,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step134341 : Forces 14 118 14 [1,3,13,0,5,10,12,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134342 : Forces 14 118 14 [1,3,0,13,5,10,12,9,7,0,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step134343 : Forces 14 118 14 [1,3,0,0,5,10,12,9,7,13,11,6,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step89811 : Forces 14 118 13 [1,3,0,0,5,10,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step134340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134341⟩, step134342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89812 : Forces 14 118 13 [1,3,0,0,5,10,0,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step51093 : Forces 14 118 12 [1,3,0,0,5,10,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step89808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89809⟩, step89810⟩, True.intro⟩, True.intro⟩, step89811⟩, True.intro⟩, True.intro⟩, step89812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27608 : Forces 14 118 11 [1,3,0,0,5,10,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51089⟩, step51090⟩, True.intro⟩, True.intro⟩, step51091⟩, True.intro⟩, True.intro⟩, step51092⟩, step51093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51094 : Forces 14 118 12 [1,3,0,0,5,0,10,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step89813 : Forces 14 118 13 [1,3,11,0,5,0,10,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89814 : Forces 14 118 13 [1,3,11,12,5,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step134344 : Forces 14 118 14 [1,3,11,0,5,12,10,9,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step134345 : Forces 14 118 14 [1,3,11,13,5,12,10,9,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step134346 : Forces 14 118 14 [1,3,11,0,5,12,10,9,7,13,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step134347 : Forces 14 118 14 [1,3,11,0,5,12,10,9,7,0,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step89815 : Forces 14 118 13 [1,3,11,0,5,12,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step134344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134346⟩, step134347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89816 : Forces 14 118 13 [1,3,11,0,5,0,10,9,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89817 : Forces 14 118 13 [1,3,11,0,5,0,10,9,7,0,12,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52923463142908)] ?_
  decide +kernel

theorem step51095 : Forces 14 118 12 [1,3,11,0,5,0,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89814⟩, True.intro⟩, step89815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89816⟩, step89817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51096 : Forces 14 118 12 [1,3,0,11,5,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step51097 : Forces 14 118 12 [1,3,0,0,5,11,10,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step51098 : Forces 14 118 12 [1,3,0,0,5,0,10,9,7,11,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0992628f34518828c2),(1,p 0x1b356a1ab48b5a0992628d2c518828c2)] ?_
  decide +kernel

theorem step51099 : Forces 14 118 12 [1,3,0,0,5,0,10,9,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step27609 : Forces 14 118 11 [1,3,0,0,5,0,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51095⟩, step51096⟩, True.intro⟩, step51097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51098⟩, step51099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27610 : Forces 14 118 11 [1,3,0,0,5,0,0,9,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad22d682a992628d34518828c2)] ?_
  decide +kernel

theorem step27611 : Forces 14 118 11 [1,3,0,0,5,0,0,9,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step14452 : Forces 14 118 10 [1,3,0,0,5,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step27605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27606⟩, step27607⟩, True.intro⟩, step27608⟩, step27609⟩, True.intro⟩, True.intro⟩, step27610⟩, step27611⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
