import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31889 : Forces 14 118 11 [1,3,0,0,6,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step59034 : Forces 14 118 12 [1,3,10,0,6,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step59035 : Forces 14 118 12 [1,3,10,11,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step101249 : Forces 14 118 13 [1,3,10,0,6,11,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step101250 : Forces 14 118 13 [1,3,10,12,6,11,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step101251 : Forces 14 118 13 [1,3,10,0,6,11,9,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step101252 : Forces 14 118 13 [1,3,10,0,6,11,9,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step101253 : Forces 14 118 13 [1,3,10,0,6,11,9,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59036 : Forces 14 118 12 [1,3,10,0,6,11,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101251⟩, True.intro⟩, step101252⟩, step101253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101254 : Forces 14 118 13 [1,3,10,0,6,0,9,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step101255 : Forces 14 118 13 [1,3,10,12,6,0,9,11,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step176112 : Forces 14 118 16 [1,3,10,0,6,12,9,11,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176113 : Forces 14 118 16 [1,3,10,15,6,12,9,11,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step182208 : Forces 14 118 17 [1,3,10,0,6,12,9,11,8,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182209 : Forces 14 118 17 [1,3,10,16,6,12,9,11,8,15,0,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step182210 : Forces 14 118 17 [1,3,10,0,6,12,9,11,8,15,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176114 : Forces 14 118 16 [1,3,10,0,6,12,9,11,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step182208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176115 : Forces 14 118 16 [1,3,10,0,6,12,9,11,8,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step165643 : Forces 14 118 15 [1,3,10,0,6,12,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step176112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176114⟩, step176115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141701 : Forces 14 118 14 [1,3,10,0,6,12,9,11,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165643
  decide +kernel

theorem step101256 : Forces 14 118 13 [1,3,10,0,6,12,9,11,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141701
  decide +kernel

theorem step101257 : Forces 14 118 13 [1,3,10,0,6,0,9,11,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101258 : Forces 14 118 13 [1,3,10,0,6,0,9,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59037 : Forces 14 118 12 [1,3,10,0,6,0,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101255⟩, True.intro⟩, step101256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101257⟩, step101258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101259 : Forces 14 118 13 [1,3,10,0,6,0,9,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step101260 : Forces 14 118 13 [1,3,10,12,6,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step176116 : Forces 14 118 16 [1,3,10,0,6,12,9,0,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176117 : Forces 14 118 16 [1,3,10,15,6,12,9,0,8,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step182211 : Forces 14 118 17 [1,3,10,0,6,12,9,15,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182212 : Forces 14 118 17 [1,3,10,16,6,12,9,15,8,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step182213 : Forces 14 118 17 [1,3,10,0,6,12,9,15,8,11,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step176118 : Forces 14 118 16 [1,3,10,0,6,12,9,15,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step182211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182214 : Forces 14 118 17 [1,3,10,0,6,12,9,0,8,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step182215 : Forces 14 118 17 [1,3,10,16,6,12,9,0,8,11,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step182216 : Forces 14 118 17 [1,3,10,0,6,12,9,16,8,11,15,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step176119 : Forces 14 118 16 [1,3,10,0,6,12,9,0,8,11,15,5,2] [] Required := by
  refine splitGap ?_ step182214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165644 : Forces 14 118 15 [1,3,10,0,6,12,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176118⟩, True.intro⟩, True.intro⟩, step176119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141702 : Forces 14 118 14 [1,3,10,0,6,12,9,0,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165644
  decide +kernel

theorem step101261 : Forces 14 118 13 [1,3,10,0,6,12,9,0,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141702
  decide +kernel

theorem step176120 : Forces 14 118 16 [1,3,10,0,6,0,9,12,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176121 : Forces 14 118 16 [1,3,10,15,6,0,9,12,8,11,0,5,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step176122 : Forces 14 118 16 [1,3,10,0,6,15,9,12,8,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176123 : Forces 14 118 16 [1,3,10,0,6,0,9,12,8,11,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165645 : Forces 14 118 15 [1,3,10,0,6,0,9,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176121⟩, True.intro⟩, step176122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141703 : Forces 14 118 14 [1,3,10,0,6,0,9,12,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165645
  decide +kernel

theorem step101262 : Forces 14 118 13 [1,3,10,0,6,0,9,12,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141703
  decide +kernel

theorem step101263 : Forces 14 118 13 [1,3,10,0,6,0,9,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59038 : Forces 14 118 12 [1,3,10,0,6,0,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step101259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101260⟩, True.intro⟩, step101261⟩, True.intro⟩, step101262⟩, True.intro⟩, True.intro⟩, step101263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59039 : Forces 14 118 12 [1,3,10,0,6,0,9,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step31890 : Forces 14 118 11 [1,3,10,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59035⟩, True.intro⟩, step59036⟩, True.intro⟩, step59037⟩, True.intro⟩, step59038⟩, step59039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59040 : Forces 14 118 12 [1,3,0,10,6,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step59041 : Forces 14 118 12 [1,3,11,10,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step101264 : Forces 14 118 13 [1,3,0,10,6,11,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step101265 : Forces 14 118 13 [1,3,12,10,6,11,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step101266 : Forces 14 118 13 [1,3,0,10,6,11,9,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step101267 : Forces 14 118 13 [1,3,0,10,6,11,9,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step101268 : Forces 14 118 13 [1,3,0,10,6,11,9,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59042 : Forces 14 118 12 [1,3,0,10,6,11,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101266⟩, True.intro⟩, step101267⟩, step101268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101269 : Forces 14 118 13 [1,3,0,10,6,0,9,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step101270 : Forces 14 118 13 [1,3,12,10,6,0,9,11,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step101271 : Forces 14 118 13 [1,3,0,10,6,12,9,11,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step101272 : Forces 14 118 13 [1,3,0,10,6,0,9,11,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101273 : Forces 14 118 13 [1,3,0,10,6,0,9,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59043 : Forces 14 118 12 [1,3,0,10,6,0,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101270⟩, True.intro⟩, True.intro⟩, step101271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101272⟩, step101273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59044 : Forces 14 118 12 [1,3,0,10,6,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step59045 : Forces 14 118 12 [1,3,0,10,6,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31891 : Forces 14 118 11 [1,3,0,10,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59041⟩, True.intro⟩, True.intro⟩, step59042⟩, True.intro⟩, step59043⟩, True.intro⟩, step59044⟩, step59045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59046 : Forces 14 118 12 [1,3,0,0,6,10,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step101274 : Forces 14 118 13 [1,3,11,0,6,10,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step101275 : Forces 14 118 13 [1,3,11,12,6,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step141704 : Forces 14 118 14 [1,3,11,0,6,10,9,12,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step141705 : Forces 14 118 14 [1,3,11,13,6,10,9,12,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step141706 : Forces 14 118 14 [1,3,11,0,6,10,9,12,8,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141707 : Forces 14 118 14 [1,3,11,0,6,10,9,12,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101276 : Forces 14 118 13 [1,3,11,0,6,10,9,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step141704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141706⟩, step141707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141708 : Forces 14 118 14 [1,3,11,0,6,10,9,0,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141709 : Forces 14 118 14 [1,3,11,13,6,10,9,0,8,12,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step185455 : Forces 14 118 18 [1,3,11,0,6,10,9,13,8,12,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185456 : Forces 14 118 18 [1,3,11,17,6,10,9,13,8,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step185457 : Forces 14 118 18 [1,3,11,0,6,10,9,13,8,12,17,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step182217 : Forces 14 118 17 [1,3,11,0,6,10,9,13,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step185455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176124 : Forces 14 118 16 [1,3,11,0,6,10,9,13,8,12,0,5,2] [] Required := by
  refine advance 4 6 ?_ step182217
  decide +kernel

theorem step165646 : Forces 14 118 15 [1,3,11,0,6,10,9,13,8,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176124
  decide +kernel

theorem step141710 : Forces 14 118 14 [1,3,11,0,6,10,9,13,8,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165646
  decide +kernel

theorem step141711 : Forces 14 118 14 [1,3,11,0,6,10,9,0,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101277 : Forces 14 118 13 [1,3,11,0,6,10,9,0,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step141708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141710⟩, True.intro⟩, True.intro⟩, step141711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101278 : Forces 14 118 13 [1,3,11,0,6,10,9,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step59047 : Forces 14 118 12 [1,3,11,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101276⟩, True.intro⟩, step101277⟩, step101278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101279 : Forces 14 118 13 [1,3,0,11,6,10,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step101280 : Forces 14 118 13 [1,3,12,11,6,10,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101281 : Forces 14 118 13 [1,3,0,11,6,10,9,12,8,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step101282 : Forces 14 118 13 [1,3,0,11,6,10,9,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step101283 : Forces 14 118 13 [1,3,0,11,6,10,9,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step59048 : Forces 14 118 12 [1,3,0,11,6,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101281⟩, True.intro⟩, step101282⟩, step101283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59049 : Forces 14 118 12 [1,3,0,0,6,10,9,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step59050 : Forces 14 118 12 [1,3,0,0,6,10,9,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step59051 : Forces 14 118 12 [1,3,0,0,6,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31892 : Forces 14 118 11 [1,3,0,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59047⟩, step59048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59049⟩, True.intro⟩, step59050⟩, step59051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59052 : Forces 14 118 12 [1,3,0,0,6,0,9,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step101284 : Forces 14 118 13 [1,3,11,0,6,0,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step101285 : Forces 14 118 13 [1,3,11,12,6,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step101286 : Forces 14 118 13 [1,3,11,0,6,12,9,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step141712 : Forces 14 118 14 [1,3,11,0,6,0,9,10,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141713 : Forces 14 118 14 [1,3,11,13,6,0,9,10,8,12,0,5,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step141714 : Forces 14 118 14 [1,3,11,0,6,13,9,10,8,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step141715 : Forces 14 118 14 [1,3,11,0,6,0,9,10,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101287 : Forces 14 118 13 [1,3,11,0,6,0,9,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step141712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141713⟩, True.intro⟩, step141714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101288 : Forces 14 118 13 [1,3,11,0,6,0,9,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59053 : Forces 14 118 12 [1,3,11,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101285⟩, True.intro⟩, step101286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101287⟩, step101288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101289 : Forces 14 118 13 [1,3,0,11,6,0,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step101290 : Forces 14 118 13 [1,3,12,11,6,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step101291 : Forces 14 118 13 [1,3,0,11,6,12,9,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step101292 : Forces 14 118 13 [1,3,0,11,6,0,9,10,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step101293 : Forces 14 118 13 [1,3,0,11,6,0,9,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59054 : Forces 14 118 12 [1,3,0,11,6,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101290⟩, True.intro⟩, True.intro⟩, step101291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101292⟩, step101293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101294 : Forces 14 118 13 [1,3,0,0,6,11,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step141716 : Forces 14 118 14 [1,3,12,0,6,11,9,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step141717 : Forces 14 118 14 [1,3,12,13,6,11,9,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step165647 : Forces 14 118 15 [1,3,12,0,6,11,9,10,8,13,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165648 : Forces 14 118 15 [1,3,12,14,6,11,9,10,8,13,0,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step165649 : Forces 14 118 15 [1,3,12,0,6,11,9,10,8,13,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step141718 : Forces 14 118 14 [1,3,12,0,6,11,9,10,8,13,0,5,2] [] Required := by
  refine splitGap ?_ step165647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141719 : Forces 14 118 14 [1,3,12,0,6,11,9,10,8,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step101295 : Forces 14 118 13 [1,3,12,0,6,11,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step141716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141718⟩, step141719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101296 : Forces 14 118 13 [1,3,0,12,6,11,9,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step101297 : Forces 14 118 13 [1,3,0,0,6,11,9,10,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step101298 : Forces 14 118 13 [1,3,0,0,6,11,9,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59055 : Forces 14 118 12 [1,3,0,0,6,11,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101295⟩, step101296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101297⟩, step101298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59056 : Forces 14 118 12 [1,3,0,0,6,0,9,10,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step59057 : Forces 14 118 12 [1,3,0,0,6,0,9,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31893 : Forces 14 118 11 [1,3,0,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59053⟩, step59054⟩, True.intro⟩, step59055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59056⟩, step59057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59058 : Forces 14 118 12 [1,3,0,0,6,0,9,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step101299 : Forces 14 118 13 [1,3,11,0,6,0,9,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step101300 : Forces 14 118 13 [1,3,11,12,6,0,9,0,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101301 : Forces 14 118 13 [1,3,11,0,6,12,9,0,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step141720 : Forces 14 118 14 [1,3,11,0,6,0,9,12,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141721 : Forces 14 118 14 [1,3,11,13,6,0,9,12,8,10,0,5,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step182218 : Forces 14 118 17 [1,3,11,0,6,13,9,12,8,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182219 : Forces 14 118 17 [1,3,11,16,6,13,9,12,8,10,0,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step182220 : Forces 14 118 17 [1,3,11,0,6,13,9,12,8,10,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step176125 : Forces 14 118 16 [1,3,11,0,6,13,9,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step182218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165650 : Forces 14 118 15 [1,3,11,0,6,13,9,12,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176125
  decide +kernel

theorem step141722 : Forces 14 118 14 [1,3,11,0,6,13,9,12,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165650
  decide +kernel

theorem step141723 : Forces 14 118 14 [1,3,11,0,6,0,9,12,8,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101302 : Forces 14 118 13 [1,3,11,0,6,0,9,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step141720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141721⟩, True.intro⟩, step141722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101303 : Forces 14 118 13 [1,3,11,0,6,0,9,0,8,10,12,5,2] [] Required := by
  refine priced 9999 [(952,p 0x2a4a0e44731468a41852082902),(1429,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step59059 : Forces 14 118 12 [1,3,11,0,6,0,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step101299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101300⟩, True.intro⟩, step101301⟩, True.intro⟩, step101302⟩, True.intro⟩, True.intro⟩, step101303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59060 : Forces 14 118 12 [1,3,0,11,6,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step101304 : Forces 14 118 13 [1,3,0,0,6,11,9,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step141724 : Forces 14 118 14 [1,3,12,0,6,11,9,0,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141725 : Forces 14 118 14 [1,3,12,13,6,11,9,0,8,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step165651 : Forces 14 118 15 [1,3,12,0,6,11,9,13,8,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165652 : Forces 14 118 15 [1,3,12,14,6,11,9,13,8,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step165653 : Forces 14 118 15 [1,3,12,0,6,11,9,13,8,10,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step141726 : Forces 14 118 14 [1,3,12,0,6,11,9,13,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step165651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141727 : Forces 14 118 14 [1,3,12,0,6,11,9,0,8,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step101305 : Forces 14 118 13 [1,3,12,0,6,11,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step141724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141726⟩, True.intro⟩, True.intro⟩, step141727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101306 : Forces 14 118 13 [1,3,0,12,6,11,9,0,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101307 : Forces 14 118 13 [1,3,0,0,6,11,9,12,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step101308 : Forces 14 118 13 [1,3,0,0,6,11,9,0,8,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59061 : Forces 14 118 12 [1,3,0,0,6,11,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step101304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101305⟩, step101306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101307⟩, True.intro⟩, True.intro⟩, step101308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101309 : Forces 14 118 13 [1,3,0,0,6,0,9,11,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141728 : Forces 14 118 14 [1,3,12,0,6,0,9,11,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141729 : Forces 14 118 14 [1,3,12,13,6,0,9,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step141730 : Forces 14 118 14 [1,3,12,0,6,13,9,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141731 : Forces 14 118 14 [1,3,12,0,6,0,9,11,8,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101310 : Forces 14 118 13 [1,3,12,0,6,0,9,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step141728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141729⟩, True.intro⟩, step141730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101311 : Forces 14 118 13 [1,3,0,12,6,0,9,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101312 : Forces 14 118 13 [1,3,0,0,6,12,9,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step101313 : Forces 14 118 13 [1,3,0,0,6,0,9,11,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59062 : Forces 14 118 12 [1,3,0,0,6,0,9,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step101309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101310⟩, step101311⟩, True.intro⟩, step101312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59063 : Forces 14 118 12 [1,3,0,0,6,0,9,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31894 : Forces 14 118 11 [1,3,0,0,6,0,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step59058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59059⟩, step59060⟩, True.intro⟩, step59061⟩, True.intro⟩, step59062⟩, True.intro⟩, True.intro⟩, step59063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59064 : Forces 14 118 12 [1,3,0,0,6,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step59065 : Forces 14 118 12 [1,3,11,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step59066 : Forces 14 118 12 [1,3,0,11,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step59067 : Forces 14 118 12 [1,3,0,0,6,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step101314 : Forces 14 118 13 [1,3,0,0,6,0,9,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101315 : Forces 14 118 13 [1,3,12,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step141732 : Forces 14 118 14 [1,3,0,12,6,0,9,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141733 : Forces 14 118 14 [1,3,13,12,6,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step141734 : Forces 14 118 14 [1,3,0,12,6,13,9,11,8,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141735 : Forces 14 118 14 [1,3,0,12,6,0,9,11,8,13,10,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step101316 : Forces 14 118 13 [1,3,0,12,6,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step141732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141733⟩, True.intro⟩, True.intro⟩, step141734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141736 : Forces 14 118 14 [1,3,0,0,6,12,9,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141737 : Forces 14 118 14 [1,3,13,0,6,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step141738 : Forces 14 118 14 [1,3,0,13,6,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141739 : Forces 14 118 14 [1,3,0,0,6,12,9,11,8,13,10,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step101317 : Forces 14 118 13 [1,3,0,0,6,12,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step141736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141737⟩, step141738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101318 : Forces 14 118 13 [1,3,0,0,6,0,9,11,8,12,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step59068 : Forces 14 118 12 [1,3,0,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step101314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101315⟩, step101316⟩, True.intro⟩, step101317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59069 : Forces 14 118 12 [1,3,0,0,6,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step31895 : Forces 14 118 11 [1,3,0,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step59064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59065⟩, step59066⟩, True.intro⟩, step59067⟩, True.intro⟩, step59068⟩, True.intro⟩, step59069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17348 : Forces 14 118 10 [1,3,0,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step31889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31890⟩, step31891⟩, True.intro⟩, step31892⟩, True.intro⟩, step31893⟩, True.intro⟩, step31894⟩, step31895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31896 : Forces 14 118 11 [1,3,0,0,6,0,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step59070 : Forces 14 118 12 [1,3,10,0,6,0,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step59071 : Forces 14 118 12 [1,3,10,11,6,0,0,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step59072 : Forces 14 118 12 [1,3,10,0,6,11,0,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step101319 : Forces 14 118 13 [1,3,10,0,6,0,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step101320 : Forces 14 118 13 [1,3,10,12,6,0,11,9,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step176126 : Forces 14 118 16 [1,3,10,0,6,12,11,9,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176127 : Forces 14 118 16 [1,3,10,15,6,12,11,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step176128 : Forces 14 118 16 [1,3,10,0,6,12,11,9,8,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step176129 : Forces 14 118 16 [1,3,10,0,6,12,11,9,8,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step165654 : Forces 14 118 15 [1,3,10,0,6,12,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step176126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176128⟩, step176129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141740 : Forces 14 118 14 [1,3,10,0,6,12,11,9,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165654
  decide +kernel

theorem step101321 : Forces 14 118 13 [1,3,10,0,6,12,11,9,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141740
  decide +kernel

theorem step101322 : Forces 14 118 13 [1,3,10,0,6,0,11,9,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101323 : Forces 14 118 13 [1,3,10,0,6,0,11,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59073 : Forces 14 118 12 [1,3,10,0,6,0,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101320⟩, True.intro⟩, step101321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101322⟩, step101323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101324 : Forces 14 118 13 [1,3,10,0,6,0,0,9,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101325 : Forces 14 118 13 [1,3,10,12,6,0,0,9,8,11,0,5,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step101326 : Forces 14 118 13 [1,3,10,0,6,12,0,9,8,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step176130 : Forces 14 118 16 [1,3,10,0,6,0,12,9,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176131 : Forces 14 118 16 [1,3,10,15,6,0,12,9,8,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step176132 : Forces 14 118 16 [1,3,10,0,6,15,12,9,8,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176133 : Forces 14 118 16 [1,3,10,0,6,0,12,9,8,11,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902)] ?_
  decide +kernel

theorem step165655 : Forces 14 118 15 [1,3,10,0,6,0,12,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step176130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176131⟩, True.intro⟩, step176132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141741 : Forces 14 118 14 [1,3,10,0,6,0,12,9,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165655
  decide +kernel

theorem step101327 : Forces 14 118 13 [1,3,10,0,6,0,12,9,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141741
  decide +kernel

theorem step101328 : Forces 14 118 13 [1,3,10,0,6,0,0,9,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59074 : Forces 14 118 12 [1,3,10,0,6,0,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step101324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101325⟩, True.intro⟩, step101326⟩, step101327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59075 : Forces 14 118 12 [1,3,10,0,6,0,0,9,8,0,11,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b2d4914a41344731468a41852082902),(3,p 0xb94a4913463142908),(1,p 0x14a5113463142908),(3,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step31897 : Forces 14 118 11 [1,3,10,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59071⟩, True.intro⟩, step59072⟩, step59073⟩, True.intro⟩, True.intro⟩, step59074⟩, step59075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59076 : Forces 14 118 12 [1,3,0,10,6,0,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step59077 : Forces 14 118 12 [1,3,11,10,6,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step59078 : Forces 14 118 12 [1,3,0,10,6,11,0,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step101329 : Forces 14 118 13 [1,3,0,10,6,0,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step101330 : Forces 14 118 13 [1,3,12,10,6,0,11,9,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step101331 : Forces 14 118 13 [1,3,0,10,6,12,11,9,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step101332 : Forces 14 118 13 [1,3,0,10,6,0,11,9,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101333 : Forces 14 118 13 [1,3,0,10,6,0,11,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59079 : Forces 14 118 12 [1,3,0,10,6,0,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101330⟩, True.intro⟩, True.intro⟩, step101331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101332⟩, step101333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59080 : Forces 14 118 12 [1,3,0,10,6,0,0,9,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step59081 : Forces 14 118 12 [1,3,0,10,6,0,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31898 : Forces 14 118 11 [1,3,0,10,6,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59077⟩, True.intro⟩, True.intro⟩, step59078⟩, step59079⟩, True.intro⟩, True.intro⟩, step59080⟩, step59081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59082 : Forces 14 118 12 [1,3,0,0,6,10,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step101334 : Forces 14 118 13 [1,3,11,0,6,10,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step101335 : Forces 14 118 13 [1,3,11,12,6,10,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step141742 : Forces 14 118 14 [1,3,11,0,6,10,12,9,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step141743 : Forces 14 118 14 [1,3,11,13,6,10,12,9,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step141744 : Forces 14 118 14 [1,3,11,0,6,10,12,9,8,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141745 : Forces 14 118 14 [1,3,11,0,6,10,12,9,8,0,13,5,2] [] Required := by
  refine priced 5 [(2,p 0xb5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step101336 : Forces 14 118 13 [1,3,11,0,6,10,12,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step141742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141744⟩, step141745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141746 : Forces 14 118 14 [1,3,11,0,6,10,0,9,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141747 : Forces 14 118 14 [1,3,11,13,6,10,0,9,8,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step141748 : Forces 14 118 14 [1,3,11,0,6,10,13,9,8,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141749 : Forces 14 118 14 [1,3,11,0,6,10,0,9,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101337 : Forces 14 118 13 [1,3,11,0,6,10,0,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step141746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141747⟩, True.intro⟩, True.intro⟩, step141748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101338 : Forces 14 118 13 [1,3,11,0,6,10,0,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59083 : Forces 14 118 12 [1,3,11,0,6,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101335⟩, True.intro⟩, True.intro⟩, step101336⟩, True.intro⟩, True.intro⟩, step101337⟩, step101338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59084 : Forces 14 118 12 [1,3,0,11,6,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step101339 : Forces 14 118 13 [1,3,0,0,6,10,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step101340 : Forces 14 118 13 [1,3,12,0,6,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101341 : Forces 14 118 13 [1,3,0,12,6,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step101342 : Forces 14 118 13 [1,3,0,0,6,10,11,9,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101343 : Forces 14 118 13 [1,3,0,0,6,10,11,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59085 : Forces 14 118 12 [1,3,0,0,6,10,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101340⟩, step101341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101342⟩, step101343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101344 : Forces 14 118 13 [1,3,0,0,6,10,0,9,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101345 : Forces 14 118 13 [1,3,12,0,6,10,0,9,8,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101346 : Forces 14 118 13 [1,3,0,12,6,10,0,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step101347 : Forces 14 118 13 [1,3,0,0,6,10,12,9,8,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step101348 : Forces 14 118 13 [1,3,0,0,6,10,0,9,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59086 : Forces 14 118 12 [1,3,0,0,6,10,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step101344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101345⟩, step101346⟩, True.intro⟩, True.intro⟩, step101347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59087 : Forces 14 118 12 [1,3,0,0,6,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31899 : Forces 14 118 11 [1,3,0,0,6,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59083⟩, step59084⟩, True.intro⟩, True.intro⟩, step59085⟩, True.intro⟩, True.intro⟩, step59086⟩, step59087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59088 : Forces 14 118 12 [1,3,0,0,6,0,10,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step101349 : Forces 14 118 13 [1,3,11,0,6,0,10,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step101350 : Forces 14 118 13 [1,3,11,12,6,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step141750 : Forces 14 118 14 [1,3,11,0,6,12,10,9,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step141751 : Forces 14 118 14 [1,3,11,13,6,12,10,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step182221 : Forces 14 118 17 [1,3,11,0,6,12,10,9,8,13,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182222 : Forces 14 118 17 [1,3,11,16,6,12,10,9,8,13,0,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step182223 : Forces 14 118 17 [1,3,11,0,6,12,10,9,8,13,16,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step176134 : Forces 14 118 16 [1,3,11,0,6,12,10,9,8,13,0,5,2] [] Required := by
  refine splitGap ?_ step182221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165656 : Forces 14 118 15 [1,3,11,0,6,12,10,9,8,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176134
  decide +kernel

theorem step141752 : Forces 14 118 14 [1,3,11,0,6,12,10,9,8,13,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165656
  decide +kernel

theorem step141753 : Forces 14 118 14 [1,3,11,0,6,12,10,9,8,0,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101351 : Forces 14 118 13 [1,3,11,0,6,12,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step141750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141752⟩, step141753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141754 : Forces 14 118 14 [1,3,11,0,6,0,10,9,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141755 : Forces 14 118 14 [1,3,11,13,6,0,10,9,8,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step141756 : Forces 14 118 14 [1,3,11,0,6,13,10,9,8,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141757 : Forces 14 118 14 [1,3,11,0,6,0,10,9,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101352 : Forces 14 118 13 [1,3,11,0,6,0,10,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step141754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141755⟩, True.intro⟩, step141756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101353 : Forces 14 118 13 [1,3,11,0,6,0,10,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59089 : Forces 14 118 12 [1,3,11,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101350⟩, True.intro⟩, step101351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101352⟩, step101353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59090 : Forces 14 118 12 [1,3,0,11,6,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step59091 : Forces 14 118 12 [1,3,0,0,6,11,10,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step59092 : Forces 14 118 12 [1,3,0,0,6,0,10,9,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step101354 : Forces 14 118 13 [1,3,0,0,6,0,10,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101355 : Forces 14 118 13 [1,3,12,0,6,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101356 : Forces 14 118 13 [1,3,0,12,6,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step101357 : Forces 14 118 13 [1,3,0,0,6,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step101358 : Forces 14 118 13 [1,3,0,0,6,0,10,9,8,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step59093 : Forces 14 118 12 [1,3,0,0,6,0,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step101354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101355⟩, step101356⟩, True.intro⟩, step101357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31900 : Forces 14 118 11 [1,3,0,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59089⟩, step59090⟩, True.intro⟩, step59091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59092⟩, step59093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59094 : Forces 14 118 12 [1,3,0,0,6,0,0,9,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step101359 : Forces 14 118 13 [1,3,11,0,6,0,0,9,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101360 : Forces 14 118 13 [1,3,11,12,6,0,0,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101361 : Forces 14 118 13 [1,3,11,0,6,12,0,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step141758 : Forces 14 118 14 [1,3,11,0,6,0,12,9,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141759 : Forces 14 118 14 [1,3,11,13,6,0,12,9,8,10,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step182224 : Forces 14 118 17 [1,3,11,0,6,13,12,9,8,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182225 : Forces 14 118 17 [1,3,11,16,6,13,12,9,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step182226 : Forces 14 118 17 [1,3,11,0,6,13,12,9,8,10,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step176135 : Forces 14 118 16 [1,3,11,0,6,13,12,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step182224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165657 : Forces 14 118 15 [1,3,11,0,6,13,12,9,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176135
  decide +kernel

theorem step141760 : Forces 14 118 14 [1,3,11,0,6,13,12,9,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165657
  decide +kernel

theorem step141761 : Forces 14 118 14 [1,3,11,0,6,0,12,9,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step101362 : Forces 14 118 13 [1,3,11,0,6,0,12,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step141758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141759⟩, True.intro⟩, step141760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101363 : Forces 14 118 13 [1,3,11,0,6,0,0,9,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59095 : Forces 14 118 12 [1,3,11,0,6,0,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step101359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101360⟩, True.intro⟩, step101361⟩, step101362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59096 : Forces 14 118 12 [1,3,0,11,6,0,0,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step59097 : Forces 14 118 12 [1,3,0,0,6,11,0,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step101364 : Forces 14 118 13 [1,3,0,0,6,0,11,9,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141762 : Forces 14 118 14 [1,3,12,0,6,0,11,9,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141763 : Forces 14 118 14 [1,3,12,13,6,0,11,9,8,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step165658 : Forces 14 118 15 [1,3,12,0,6,13,11,9,8,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165659 : Forces 14 118 15 [1,3,12,14,6,13,11,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step165660 : Forces 14 118 15 [1,3,12,0,6,13,11,9,8,10,14,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step141764 : Forces 14 118 14 [1,3,12,0,6,13,11,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step165658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141765 : Forces 14 118 14 [1,3,12,0,6,0,11,9,8,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101365 : Forces 14 118 13 [1,3,12,0,6,0,11,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step141762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141763⟩, True.intro⟩, step141764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101366 : Forces 14 118 13 [1,3,0,12,6,0,11,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101367 : Forces 14 118 13 [1,3,0,0,6,12,11,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step101368 : Forces 14 118 13 [1,3,0,0,6,0,11,9,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59098 : Forces 14 118 12 [1,3,0,0,6,0,11,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step101364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101365⟩, step101366⟩, True.intro⟩, step101367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59099 : Forces 14 118 12 [1,3,0,0,6,0,0,9,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31901 : Forces 14 118 11 [1,3,0,0,6,0,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step59094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59095⟩, step59096⟩, True.intro⟩, step59097⟩, step59098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31902 : Forces 14 118 11 [1,3,0,0,6,0,0,9,8,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step17349 : Forces 14 118 10 [1,3,0,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step31896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31897⟩, step31898⟩, True.intro⟩, step31899⟩, step31900⟩, True.intro⟩, True.intro⟩, step31901⟩, step31902⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
