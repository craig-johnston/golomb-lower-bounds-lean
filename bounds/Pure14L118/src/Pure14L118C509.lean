import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32855 : Forces 14 118 11 [1,3,0,0,8,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62418 : Forces 14 118 12 [1,3,10,0,8,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step62419 : Forces 14 118 12 [1,3,10,11,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6db29492a4a0e4473143188)] ?_
  decide +kernel

theorem step108274 : Forces 14 118 13 [1,3,10,0,8,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108275 : Forces 14 118 13 [1,3,10,12,8,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step176971 : Forces 14 118 16 [1,3,10,0,8,11,9,12,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176972 : Forces 14 118 16 [1,3,10,15,8,11,9,12,6,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step176973 : Forces 14 118 16 [1,3,10,0,8,11,9,12,6,15,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step176974 : Forces 14 118 16 [1,3,10,0,8,11,9,12,6,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166996 : Forces 14 118 15 [1,3,10,0,8,11,9,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step176971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176973⟩, step176974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147579 : Forces 14 118 14 [1,3,10,0,8,11,9,12,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166996
  decide +kernel

theorem step108276 : Forces 14 118 13 [1,3,10,0,8,11,9,12,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147579
  decide +kernel

theorem step176975 : Forces 14 118 16 [1,3,10,0,8,11,9,0,6,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176976 : Forces 14 118 16 [1,3,10,15,8,11,9,0,6,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step182811 : Forces 14 118 17 [1,3,10,0,8,11,9,15,6,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182812 : Forces 14 118 17 [1,3,10,16,8,11,9,15,6,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step182813 : Forces 14 118 17 [1,3,10,0,8,11,9,15,6,12,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step176977 : Forces 14 118 16 [1,3,10,0,8,11,9,15,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step182811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176978 : Forces 14 118 16 [1,3,10,0,8,11,9,0,6,12,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166997 : Forces 14 118 15 [1,3,10,0,8,11,9,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step176975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176977⟩, True.intro⟩, True.intro⟩, step176978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147580 : Forces 14 118 14 [1,3,10,0,8,11,9,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166997
  decide +kernel

theorem step108277 : Forces 14 118 13 [1,3,10,0,8,11,9,0,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147580
  decide +kernel

theorem step108278 : Forces 14 118 13 [1,3,10,0,8,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62420 : Forces 14 118 12 [1,3,10,0,8,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108276⟩, True.intro⟩, step108277⟩, step108278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108279 : Forces 14 118 13 [1,3,10,0,8,0,9,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step108280 : Forces 14 118 13 [1,3,10,12,8,0,9,11,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step108281 : Forces 14 118 13 [1,3,10,0,8,12,9,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step176979 : Forces 14 118 16 [1,3,10,0,8,0,9,11,6,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176980 : Forces 14 118 16 [1,3,10,15,8,0,9,11,6,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step182814 : Forces 14 118 17 [1,3,10,0,8,15,9,11,6,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182815 : Forces 14 118 17 [1,3,10,16,8,15,9,11,6,12,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step182816 : Forces 14 118 17 [1,3,10,0,8,15,9,11,6,12,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step176981 : Forces 14 118 16 [1,3,10,0,8,15,9,11,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step182814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176982 : Forces 14 118 16 [1,3,10,0,8,0,9,11,6,12,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step166998 : Forces 14 118 15 [1,3,10,0,8,0,9,11,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step176979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176980⟩, True.intro⟩, step176981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147581 : Forces 14 118 14 [1,3,10,0,8,0,9,11,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166998
  decide +kernel

theorem step108282 : Forces 14 118 13 [1,3,10,0,8,0,9,11,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147581
  decide +kernel

theorem step108283 : Forces 14 118 13 [1,3,10,0,8,0,9,11,6,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62421 : Forces 14 118 12 [1,3,10,0,8,0,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108280⟩, True.intro⟩, step108281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108282⟩, step108283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108284 : Forces 14 118 13 [1,3,10,0,8,0,9,0,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step108285 : Forces 14 118 13 [1,3,10,12,8,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step176983 : Forces 14 118 16 [1,3,10,0,8,12,9,0,6,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176984 : Forces 14 118 16 [1,3,10,15,8,12,9,0,6,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step176985 : Forces 14 118 16 [1,3,10,0,8,12,9,15,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176986 : Forces 14 118 16 [1,3,10,0,8,12,9,0,6,11,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166999 : Forces 14 118 15 [1,3,10,0,8,12,9,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step176983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176985⟩, True.intro⟩, True.intro⟩, step176986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147582 : Forces 14 118 14 [1,3,10,0,8,12,9,0,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166999
  decide +kernel

theorem step108286 : Forces 14 118 13 [1,3,10,0,8,12,9,0,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147582
  decide +kernel

theorem step176987 : Forces 14 118 16 [1,3,10,0,8,0,9,12,6,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176988 : Forces 14 118 16 [1,3,10,15,8,0,9,12,6,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step182817 : Forces 14 118 17 [1,3,10,0,8,15,9,12,6,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182818 : Forces 14 118 17 [1,3,10,16,8,15,9,12,6,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step182819 : Forces 14 118 17 [1,3,10,0,8,15,9,12,6,11,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step176989 : Forces 14 118 16 [1,3,10,0,8,15,9,12,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step182817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176990 : Forces 14 118 16 [1,3,10,0,8,0,9,12,6,11,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902)] ?_
  decide +kernel

theorem step167000 : Forces 14 118 15 [1,3,10,0,8,0,9,12,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step176987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176988⟩, True.intro⟩, step176989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147583 : Forces 14 118 14 [1,3,10,0,8,0,9,12,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167000
  decide +kernel

theorem step108287 : Forces 14 118 13 [1,3,10,0,8,0,9,12,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147583
  decide +kernel

theorem step108288 : Forces 14 118 13 [1,3,10,0,8,0,9,0,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62422 : Forces 14 118 12 [1,3,10,0,8,0,9,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108285⟩, True.intro⟩, step108286⟩, True.intro⟩, step108287⟩, True.intro⟩, True.intro⟩, step108288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62423 : Forces 14 118 12 [1,3,10,0,8,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step32856 : Forces 14 118 11 [1,3,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62419⟩, True.intro⟩, step62420⟩, True.intro⟩, step62421⟩, True.intro⟩, step62422⟩, step62423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62424 : Forces 14 118 12 [1,3,0,10,8,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step62425 : Forces 14 118 12 [1,3,11,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6db29492a4a0e4473143188)] ?_
  decide +kernel

theorem step108289 : Forces 14 118 13 [1,3,0,10,8,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108290 : Forces 14 118 13 [1,3,12,10,8,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step108291 : Forces 14 118 13 [1,3,0,10,8,11,9,12,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step108292 : Forces 14 118 13 [1,3,0,10,8,11,9,0,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step108293 : Forces 14 118 13 [1,3,0,10,8,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62426 : Forces 14 118 12 [1,3,0,10,8,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108291⟩, True.intro⟩, step108292⟩, step108293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108294 : Forces 14 118 13 [1,3,0,10,8,0,9,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step108295 : Forces 14 118 13 [1,3,12,10,8,0,9,11,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step108296 : Forces 14 118 13 [1,3,0,10,8,12,9,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step108297 : Forces 14 118 13 [1,3,0,10,8,0,9,11,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step108298 : Forces 14 118 13 [1,3,0,10,8,0,9,11,6,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62427 : Forces 14 118 12 [1,3,0,10,8,0,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108295⟩, True.intro⟩, True.intro⟩, step108296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108297⟩, step108298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62428 : Forces 14 118 12 [1,3,0,10,8,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step62429 : Forces 14 118 12 [1,3,0,10,8,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32857 : Forces 14 118 11 [1,3,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62425⟩, True.intro⟩, True.intro⟩, step62426⟩, True.intro⟩, step62427⟩, True.intro⟩, step62428⟩, step62429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62430 : Forces 14 118 12 [1,3,0,0,8,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step108299 : Forces 14 118 13 [1,3,11,0,8,10,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108300 : Forces 14 118 13 [1,3,11,12,8,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step108301 : Forces 14 118 13 [1,3,11,0,8,10,9,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108302 : Forces 14 118 13 [1,3,11,0,8,10,9,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step108303 : Forces 14 118 13 [1,3,11,0,8,10,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62431 : Forces 14 118 12 [1,3,11,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108301⟩, True.intro⟩, step108302⟩, step108303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62432 : Forces 14 118 12 [1,3,0,11,8,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step108304 : Forces 14 118 13 [1,3,0,0,8,10,9,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step147584 : Forces 14 118 14 [1,3,12,0,8,10,9,11,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step147585 : Forces 14 118 14 [1,3,12,13,8,10,9,11,6,0,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step147586 : Forces 14 118 14 [1,3,12,0,8,10,9,11,6,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step147587 : Forces 14 118 14 [1,3,12,0,8,10,9,11,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108305 : Forces 14 118 13 [1,3,12,0,8,10,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147586⟩, step147587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108306 : Forces 14 118 13 [1,3,0,12,8,10,9,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step108307 : Forces 14 118 13 [1,3,0,0,8,10,9,11,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step108308 : Forces 14 118 13 [1,3,0,0,8,10,9,11,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62433 : Forces 14 118 12 [1,3,0,0,8,10,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108305⟩, step108306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108307⟩, step108308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108309 : Forces 14 118 13 [1,3,0,0,8,10,9,0,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step147588 : Forces 14 118 14 [1,3,12,0,8,10,9,0,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step147589 : Forces 14 118 14 [1,3,12,13,8,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step147590 : Forces 14 118 14 [1,3,12,0,8,10,9,13,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147591 : Forces 14 118 14 [1,3,12,0,8,10,9,0,6,11,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step108310 : Forces 14 118 13 [1,3,12,0,8,10,9,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147590⟩, True.intro⟩, True.intro⟩, step147591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108311 : Forces 14 118 13 [1,3,0,12,8,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108312 : Forces 14 118 13 [1,3,0,0,8,10,9,12,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108313 : Forces 14 118 13 [1,3,0,0,8,10,9,0,6,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62434 : Forces 14 118 12 [1,3,0,0,8,10,9,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108310⟩, step108311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108312⟩, True.intro⟩, True.intro⟩, step108313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62435 : Forces 14 118 12 [1,3,0,0,8,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32858 : Forces 14 118 11 [1,3,0,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62431⟩, step62432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62433⟩, True.intro⟩, step62434⟩, step62435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62436 : Forces 14 118 12 [1,3,0,0,8,0,9,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step108314 : Forces 14 118 13 [1,3,11,0,8,0,9,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step108315 : Forces 14 118 13 [1,3,11,12,8,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x36d96a48a520528e4c83143988),(667,p 0x36d96a48a520528e4473143188),(1000,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step147592 : Forces 14 118 14 [1,3,11,0,8,12,9,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step147593 : Forces 14 118 14 [1,3,11,13,8,12,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147594 : Forces 14 118 14 [1,3,11,0,8,12,9,10,6,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step147595 : Forces 14 118 14 [1,3,11,0,8,12,9,10,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108316 : Forces 14 118 13 [1,3,11,0,8,12,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147594⟩, step147595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147596 : Forces 14 118 14 [1,3,11,0,8,0,9,10,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step147597 : Forces 14 118 14 [1,3,11,13,8,0,9,10,6,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step185610 : Forces 14 118 18 [1,3,11,0,8,13,9,10,6,12,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185611 : Forces 14 118 18 [1,3,11,17,8,13,9,10,6,12,0,5,2] [] Required := by
  refine collision 2 4 7 10 28 ?_
  decide +kernel

theorem step185612 : Forces 14 118 18 [1,3,11,0,8,13,9,10,6,12,17,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step182820 : Forces 14 118 17 [1,3,11,0,8,13,9,10,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step185610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176991 : Forces 14 118 16 [1,3,11,0,8,13,9,10,6,12,0,5,2] [] Required := by
  refine advance 7 9 ?_ step182820
  decide +kernel

theorem step167001 : Forces 14 118 15 [1,3,11,0,8,13,9,10,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176991
  decide +kernel

theorem step147598 : Forces 14 118 14 [1,3,11,0,8,13,9,10,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167001
  decide +kernel

theorem step147599 : Forces 14 118 14 [1,3,11,0,8,0,9,10,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108317 : Forces 14 118 13 [1,3,11,0,8,0,9,10,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147597⟩, True.intro⟩, step147598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108318 : Forces 14 118 13 [1,3,11,0,8,0,9,10,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62437 : Forces 14 118 12 [1,3,11,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108315⟩, True.intro⟩, step108316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108317⟩, step108318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62438 : Forces 14 118 12 [1,3,0,11,8,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step62439 : Forces 14 118 12 [1,3,0,0,8,11,9,10,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step108319 : Forces 14 118 13 [1,3,0,0,8,0,9,10,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step108320 : Forces 14 118 13 [1,3,12,0,8,0,9,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108321 : Forces 14 118 13 [1,3,0,12,8,0,9,10,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step108322 : Forces 14 118 13 [1,3,0,0,8,12,9,10,6,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step108323 : Forces 14 118 13 [1,3,0,0,8,0,9,10,6,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62440 : Forces 14 118 12 [1,3,0,0,8,0,9,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108320⟩, step108321⟩, True.intro⟩, step108322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62441 : Forces 14 118 12 [1,3,0,0,8,0,9,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32859 : Forces 14 118 11 [1,3,0,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62437⟩, step62438⟩, True.intro⟩, step62439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62440⟩, step62441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62442 : Forces 14 118 12 [1,3,0,0,8,0,9,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step108324 : Forces 14 118 13 [1,3,11,0,8,0,9,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step108325 : Forces 14 118 13 [1,3,11,12,8,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step147600 : Forces 14 118 14 [1,3,11,0,8,12,9,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step147601 : Forces 14 118 14 [1,3,11,13,8,12,9,0,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147602 : Forces 14 118 14 [1,3,11,0,8,12,9,13,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step147603 : Forces 14 118 14 [1,3,11,0,8,12,9,0,6,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108326 : Forces 14 118 13 [1,3,11,0,8,12,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147602⟩, True.intro⟩, True.intro⟩, step147603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147604 : Forces 14 118 14 [1,3,11,0,8,0,9,12,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step147605 : Forces 14 118 14 [1,3,11,13,8,0,9,12,6,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step147606 : Forces 14 118 14 [1,3,11,0,8,13,9,12,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147607 : Forces 14 118 14 [1,3,11,0,8,0,9,12,6,10,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step108327 : Forces 14 118 13 [1,3,11,0,8,0,9,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147605⟩, True.intro⟩, step147606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108328 : Forces 14 118 13 [1,3,11,0,8,0,9,0,6,10,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e44731468a41852082902),(1,p 0x2a520e44731458a41852082902),(3,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step62443 : Forces 14 118 12 [1,3,11,0,8,0,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108325⟩, True.intro⟩, step108326⟩, True.intro⟩, step108327⟩, True.intro⟩, True.intro⟩, step108328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62444 : Forces 14 118 12 [1,3,0,11,8,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step108329 : Forces 14 118 13 [1,3,0,0,8,11,9,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108330 : Forces 14 118 13 [1,3,12,0,8,11,9,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108331 : Forces 14 118 13 [1,3,0,12,8,11,9,0,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step108332 : Forces 14 118 13 [1,3,0,0,8,11,9,12,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step108333 : Forces 14 118 13 [1,3,0,0,8,11,9,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62445 : Forces 14 118 12 [1,3,0,0,8,11,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108330⟩, step108331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108332⟩, True.intro⟩, True.intro⟩, step108333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108334 : Forces 14 118 13 [1,3,0,0,8,0,9,11,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step108335 : Forces 14 118 13 [1,3,12,0,8,0,9,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108336 : Forces 14 118 13 [1,3,0,12,8,0,9,11,6,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step108337 : Forces 14 118 13 [1,3,0,0,8,12,9,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step108338 : Forces 14 118 13 [1,3,0,0,8,0,9,11,6,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62446 : Forces 14 118 12 [1,3,0,0,8,0,9,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108335⟩, step108336⟩, True.intro⟩, step108337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62447 : Forces 14 118 12 [1,3,0,0,8,0,9,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32860 : Forces 14 118 11 [1,3,0,0,8,0,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62443⟩, step62444⟩, True.intro⟩, step62445⟩, True.intro⟩, step62446⟩, True.intro⟩, True.intro⟩, step62447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62448 : Forces 14 118 12 [1,3,0,0,8,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62449 : Forces 14 118 12 [1,3,11,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step108339 : Forces 14 118 13 [1,3,0,11,8,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108340 : Forces 14 118 13 [1,3,12,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step147608 : Forces 14 118 14 [1,3,0,11,8,12,9,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147609 : Forces 14 118 14 [1,3,13,11,8,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step147610 : Forces 14 118 14 [1,3,0,11,8,12,9,13,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147611 : Forces 14 118 14 [1,3,0,11,8,12,9,0,6,13,10,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step108341 : Forces 14 118 13 [1,3,0,11,8,12,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147610⟩, True.intro⟩, step147611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147612 : Forces 14 118 14 [1,3,0,11,8,0,9,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147613 : Forces 14 118 14 [1,3,13,11,8,0,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step147614 : Forces 14 118 14 [1,3,0,11,8,13,9,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147615 : Forces 14 118 14 [1,3,0,11,8,0,9,12,6,13,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step108342 : Forces 14 118 13 [1,3,0,11,8,0,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147613⟩, True.intro⟩, True.intro⟩, step147614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108343 : Forces 14 118 13 [1,3,0,11,8,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x2e520e4c831439882c518828c2),(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step62450 : Forces 14 118 12 [1,3,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108340⟩, True.intro⟩, True.intro⟩, step108341⟩, True.intro⟩, step108342⟩, True.intro⟩, step108343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108344 : Forces 14 118 13 [1,3,0,0,8,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step108345 : Forces 14 118 13 [1,3,12,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step108346 : Forces 14 118 13 [1,3,0,12,8,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step147616 : Forces 14 118 14 [1,3,0,0,8,11,9,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step147617 : Forces 14 118 14 [1,3,13,0,8,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step147618 : Forces 14 118 14 [1,3,0,13,8,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147619 : Forces 14 118 14 [1,3,0,0,8,11,9,12,6,13,10,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step108347 : Forces 14 118 13 [1,3,0,0,8,11,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147617⟩, step147618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108348 : Forces 14 118 13 [1,3,0,0,8,11,9,0,6,12,10,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step62451 : Forces 14 118 12 [1,3,0,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108345⟩, step108346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108347⟩, True.intro⟩, step108348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62452 : Forces 14 118 12 [1,3,0,0,8,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step62453 : Forces 14 118 12 [1,3,0,0,8,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step32861 : Forces 14 118 11 [1,3,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step62448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62449⟩, step62450⟩, True.intro⟩, step62451⟩, True.intro⟩, step62452⟩, True.intro⟩, step62453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17548 : Forces 14 118 10 [1,3,0,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32856⟩, step32857⟩, True.intro⟩, step32858⟩, True.intro⟩, step32859⟩, True.intro⟩, step32860⟩, step32861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32862 : Forces 14 118 11 [1,3,0,0,8,0,0,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step32863 : Forces 14 118 11 [1,3,10,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step62454 : Forces 14 118 12 [1,3,0,10,8,0,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step62455 : Forces 14 118 12 [1,3,11,10,8,0,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108349 : Forces 14 118 13 [1,3,0,10,8,11,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108350 : Forces 14 118 13 [1,3,12,10,8,11,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step147620 : Forces 14 118 14 [1,3,0,10,8,11,12,9,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147621 : Forces 14 118 14 [1,3,13,10,8,11,12,9,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step147622 : Forces 14 118 14 [1,3,0,10,8,11,12,9,6,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step147623 : Forces 14 118 14 [1,3,0,10,8,11,12,9,6,0,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step108351 : Forces 14 118 13 [1,3,0,10,8,11,12,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147622⟩, step147623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108352 : Forces 14 118 13 [1,3,0,10,8,11,0,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step108353 : Forces 14 118 13 [1,3,0,10,8,11,0,9,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62456 : Forces 14 118 12 [1,3,0,10,8,11,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108351⟩, True.intro⟩, True.intro⟩, step108352⟩, step108353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108354 : Forces 14 118 13 [1,3,0,10,8,0,11,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step108355 : Forces 14 118 13 [1,3,12,10,8,0,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108356 : Forces 14 118 13 [1,3,0,10,8,12,11,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step108357 : Forces 14 118 13 [1,3,0,10,8,0,11,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step147624 : Forces 14 118 14 [1,3,0,10,8,0,11,9,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147625 : Forces 14 118 14 [1,3,13,10,8,0,11,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step167002 : Forces 14 118 15 [1,3,0,10,8,13,11,9,6,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167003 : Forces 14 118 15 [1,3,14,10,8,13,11,9,6,0,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step167004 : Forces 14 118 15 [1,3,0,10,8,13,11,9,6,14,12,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step147626 : Forces 14 118 14 [1,3,0,10,8,13,11,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step167002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147627 : Forces 14 118 14 [1,3,0,10,8,0,11,9,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108358 : Forces 14 118 13 [1,3,0,10,8,0,11,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147625⟩, True.intro⟩, True.intro⟩, step147626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62457 : Forces 14 118 12 [1,3,0,10,8,0,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108355⟩, True.intro⟩, True.intro⟩, step108356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108357⟩, step108358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62458 : Forces 14 118 12 [1,3,0,10,8,0,0,9,6,11,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step62459 : Forces 14 118 12 [1,3,0,10,8,0,0,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32864 : Forces 14 118 11 [1,3,0,10,8,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62455⟩, True.intro⟩, True.intro⟩, step62456⟩, step62457⟩, True.intro⟩, True.intro⟩, step62458⟩, step62459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62460 : Forces 14 118 12 [1,3,0,0,8,10,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step62461 : Forces 14 118 12 [1,3,11,0,8,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108359 : Forces 14 118 13 [1,3,0,11,8,10,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108360 : Forces 14 118 13 [1,3,12,11,8,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step147628 : Forces 14 118 14 [1,3,0,11,8,10,12,9,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147629 : Forces 14 118 14 [1,3,13,11,8,10,12,9,6,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step147630 : Forces 14 118 14 [1,3,0,11,8,10,12,9,6,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step147631 : Forces 14 118 14 [1,3,0,11,8,10,12,9,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step108361 : Forces 14 118 13 [1,3,0,11,8,10,12,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147630⟩, step147631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108362 : Forces 14 118 13 [1,3,0,11,8,10,0,9,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step108363 : Forces 14 118 13 [1,3,0,11,8,10,0,9,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62462 : Forces 14 118 12 [1,3,0,11,8,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108361⟩, True.intro⟩, True.intro⟩, step108362⟩, step108363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108364 : Forces 14 118 13 [1,3,0,0,8,10,11,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step108365 : Forces 14 118 13 [1,3,12,0,8,10,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108366 : Forces 14 118 13 [1,3,0,12,8,10,11,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step108367 : Forces 14 118 13 [1,3,0,0,8,10,11,9,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step147632 : Forces 14 118 14 [1,3,0,0,8,10,11,9,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step147633 : Forces 14 118 14 [1,3,13,0,8,10,11,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step147634 : Forces 14 118 14 [1,3,0,13,8,10,11,9,6,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147635 : Forces 14 118 14 [1,3,0,0,8,10,11,9,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108368 : Forces 14 118 13 [1,3,0,0,8,10,11,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147633⟩, step147634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62463 : Forces 14 118 12 [1,3,0,0,8,10,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108365⟩, step108366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108367⟩, step108368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62464 : Forces 14 118 12 [1,3,0,0,8,10,0,9,6,11,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step62465 : Forces 14 118 12 [1,3,0,0,8,10,0,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32865 : Forces 14 118 11 [1,3,0,0,8,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62461⟩, step62462⟩, True.intro⟩, True.intro⟩, step62463⟩, True.intro⟩, True.intro⟩, step62464⟩, step62465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62466 : Forces 14 118 12 [1,3,0,0,8,0,10,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step62467 : Forces 14 118 12 [1,3,11,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step62468 : Forces 14 118 12 [1,3,0,11,8,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step62469 : Forces 14 118 12 [1,3,0,0,8,11,10,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step108369 : Forces 14 118 13 [1,3,0,0,8,0,10,9,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step108370 : Forces 14 118 13 [1,3,12,0,8,0,10,9,6,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108371 : Forces 14 118 13 [1,3,0,12,8,0,10,9,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step108372 : Forces 14 118 13 [1,3,0,0,8,12,10,9,6,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step108373 : Forces 14 118 13 [1,3,0,0,8,0,10,9,6,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62470 : Forces 14 118 12 [1,3,0,0,8,0,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108370⟩, step108371⟩, True.intro⟩, step108372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108374 : Forces 14 118 13 [1,3,0,0,8,0,10,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step108375 : Forces 14 118 13 [1,3,12,0,8,0,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147636 : Forces 14 118 14 [1,3,0,12,8,0,10,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147637 : Forces 14 118 14 [1,3,13,12,8,0,10,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step167005 : Forces 14 118 15 [1,3,0,12,8,13,10,9,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167006 : Forces 14 118 15 [1,3,14,12,8,13,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step167007 : Forces 14 118 15 [1,3,0,12,8,13,10,9,6,14,11,5,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step147638 : Forces 14 118 14 [1,3,0,12,8,13,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step167005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147639 : Forces 14 118 14 [1,3,0,12,8,0,10,9,6,13,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108376 : Forces 14 118 13 [1,3,0,12,8,0,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147637⟩, True.intro⟩, True.intro⟩, step147638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147640 : Forces 14 118 14 [1,3,0,0,8,12,10,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step147641 : Forces 14 118 14 [1,3,13,0,8,12,10,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step167008 : Forces 14 118 15 [1,3,0,13,8,12,10,9,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167009 : Forces 14 118 15 [1,3,14,13,8,12,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step167010 : Forces 14 118 15 [1,3,0,13,8,12,10,9,6,14,11,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step147642 : Forces 14 118 14 [1,3,0,13,8,12,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step167008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147643 : Forces 14 118 14 [1,3,0,0,8,12,10,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step108377 : Forces 14 118 13 [1,3,0,0,8,12,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147641⟩, step147642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108378 : Forces 14 118 13 [1,3,0,0,8,0,10,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62471 : Forces 14 118 12 [1,3,0,0,8,0,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108375⟩, step108376⟩, True.intro⟩, step108377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32866 : Forces 14 118 11 [1,3,0,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62467⟩, step62468⟩, True.intro⟩, step62469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62470⟩, step62471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32867 : Forces 14 118 11 [1,3,0,0,8,0,0,9,6,10,0,5,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step32868 : Forces 14 118 11 [1,3,0,0,8,0,0,9,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step17549 : Forces 14 118 10 [1,3,0,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32863⟩, step32864⟩, True.intro⟩, step32865⟩, step32866⟩, True.intro⟩, True.intro⟩, step32867⟩, step32868⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
