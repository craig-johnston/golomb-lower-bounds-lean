import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27225 : Forces 14 118 11 [1,3,0,0,5,0,6,0,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50245 : Forces 14 118 12 [1,3,10,0,5,0,6,0,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step50246 : Forces 14 118 12 [1,3,10,11,5,0,6,0,8,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step50247 : Forces 14 118 12 [1,3,10,0,5,11,6,0,8,0,0,7,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290712830941478e41862083102),(666,p 0xc94a5084202108),(2667,p 0x5ca5284210)] ?_
  decide +kernel

theorem step88753 : Forces 14 118 13 [1,3,10,0,5,0,6,11,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step88754 : Forces 14 118 13 [1,3,10,12,5,0,6,11,8,0,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step88755 : Forces 14 118 13 [1,3,10,0,5,12,6,11,8,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step88756 : Forces 14 118 13 [1,3,10,0,5,0,6,11,8,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step88757 : Forces 14 118 13 [1,3,10,0,5,0,6,11,8,0,12,7,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step50248 : Forces 14 118 12 [1,3,10,0,5,0,6,11,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step88753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88754⟩, True.intro⟩, step88755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88756⟩, step88757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88758 : Forces 14 118 13 [1,3,10,0,5,0,6,0,8,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step88759 : Forces 14 118 13 [1,3,10,12,5,0,6,0,8,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step173790 : Forces 14 118 16 [1,3,10,0,5,12,6,0,8,11,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173791 : Forces 14 118 16 [1,3,10,15,5,12,6,0,8,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step173792 : Forces 14 118 16 [1,3,10,0,5,12,6,15,8,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step180848 : Forces 14 118 17 [1,3,10,0,5,12,6,0,8,11,15,7,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step180849 : Forces 14 118 17 [1,3,10,16,5,12,6,0,8,11,15,7,2] [] Required := by
  refine collision 0 5 9 13 35 ?_
  decide +kernel

theorem step180850 : Forces 14 118 17 [1,3,10,0,5,12,6,16,8,11,15,7,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step173793 : Forces 14 118 16 [1,3,10,0,5,12,6,0,8,11,15,7,2] [] Required := by
  refine splitGap ?_ step180848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161105 : Forces 14 118 15 [1,3,10,0,5,12,6,0,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step173790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173792⟩, True.intro⟩, True.intro⟩, step173793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133871 : Forces 14 118 14 [1,3,10,0,5,12,6,0,8,11,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161105
  decide +kernel

theorem step88760 : Forces 14 118 13 [1,3,10,0,5,12,6,0,8,11,0,7,2] [] Required := by
  refine advance 1 3 ?_ step133871
  decide +kernel

theorem step88761 : Forces 14 118 13 [1,3,10,0,5,0,6,12,8,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step88762 : Forces 14 118 13 [1,3,10,0,5,0,6,0,8,11,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step50249 : Forces 14 118 12 [1,3,10,0,5,0,6,0,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step88758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88759⟩, True.intro⟩, step88760⟩, True.intro⟩, step88761⟩, True.intro⟩, True.intro⟩, step88762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88763 : Forces 14 118 13 [1,3,10,0,5,0,6,0,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step88764 : Forces 14 118 13 [1,3,10,12,5,0,6,0,8,0,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step88765 : Forces 14 118 13 [1,3,10,0,5,12,6,0,8,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step88766 : Forces 14 118 13 [1,3,10,0,5,0,6,12,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step88767 : Forces 14 118 13 [1,3,10,0,5,0,6,0,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50250 : Forces 14 118 12 [1,3,10,0,5,0,6,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step88763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88764⟩, True.intro⟩, step88765⟩, True.intro⟩, step88766⟩, True.intro⟩, step88767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27226 : Forces 14 118 11 [1,3,10,0,5,0,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step50245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50246⟩, True.intro⟩, step50247⟩, True.intro⟩, step50248⟩, True.intro⟩, step50249⟩, step50250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27227 : Forces 14 118 11 [1,3,0,10,5,0,6,0,8,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step27228 : Forces 14 118 11 [1,3,0,0,5,10,6,0,8,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e250612828f34518828c2),(1,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step50251 : Forces 14 118 12 [1,3,0,0,5,0,6,10,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step88768 : Forces 14 118 13 [1,3,11,0,5,0,6,10,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step88769 : Forces 14 118 13 [1,3,11,12,5,0,6,10,8,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step88770 : Forces 14 118 13 [1,3,11,0,5,12,6,10,8,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step88771 : Forces 14 118 13 [1,3,11,0,5,0,6,10,8,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step133872 : Forces 14 118 14 [1,3,11,0,5,0,6,10,8,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step133873 : Forces 14 118 14 [1,3,11,13,5,0,6,10,8,0,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133874 : Forces 14 118 14 [1,3,11,0,5,13,6,10,8,0,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step133875 : Forces 14 118 14 [1,3,11,0,5,0,6,10,8,13,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88772 : Forces 14 118 13 [1,3,11,0,5,0,6,10,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step133872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133873⟩, True.intro⟩, step133874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50252 : Forces 14 118 12 [1,3,11,0,5,0,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step88768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88769⟩, True.intro⟩, step88770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88771⟩, step88772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50253 : Forces 14 118 12 [1,3,0,11,5,0,6,10,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50254 : Forces 14 118 12 [1,3,0,0,5,11,6,10,8,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step50255 : Forces 14 118 12 [1,3,0,0,5,0,6,10,8,11,0,7,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48b5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step50256 : Forces 14 118 12 [1,3,0,0,5,0,6,10,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step27229 : Forces 14 118 11 [1,3,0,0,5,0,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step50251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50252⟩, step50253⟩, True.intro⟩, step50254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50255⟩, step50256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50257 : Forces 14 118 12 [1,3,0,0,5,0,6,0,8,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step88773 : Forces 14 118 13 [1,3,11,0,5,0,6,0,8,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step88774 : Forces 14 118 13 [1,3,11,12,5,0,6,0,8,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step88775 : Forces 14 118 13 [1,3,11,0,5,12,6,0,8,10,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step88776 : Forces 14 118 13 [1,3,11,0,5,0,6,12,8,10,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step88777 : Forces 14 118 13 [1,3,11,0,5,0,6,0,8,10,12,7,2] [] Required := by
  refine priced 9998 [(233,p 0x2e520e4c831478a41852082902),(465,p 0x2a520e4c831478a41852082902),(232,p 0x2a520e4c831468a41852082902),(465,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step50258 : Forces 14 118 12 [1,3,11,0,5,0,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step88773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88774⟩, True.intro⟩, step88775⟩, True.intro⟩, step88776⟩, True.intro⟩, True.intro⟩, step88777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50259 : Forces 14 118 12 [1,3,0,11,5,0,6,0,8,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step50260 : Forces 14 118 12 [1,3,0,0,5,11,6,0,8,10,0,7,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435692a520e250612828f2c518828c2),(454,p 0x366ad435692a520e250610828f2c518828c2),(455,p 0x6cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step50261 : Forces 14 118 12 [1,3,0,0,5,0,6,11,8,10,0,7,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48b5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step50262 : Forces 14 118 12 [1,3,0,0,5,0,6,0,8,10,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step27230 : Forces 14 118 11 [1,3,0,0,5,0,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step50257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50258⟩, step50259⟩, True.intro⟩, step50260⟩, True.intro⟩, step50261⟩, True.intro⟩, True.intro⟩, step50262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50263 : Forces 14 118 12 [1,3,0,0,5,0,6,0,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step88778 : Forces 14 118 13 [1,3,11,0,5,0,6,0,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step88779 : Forces 14 118 13 [1,3,11,12,5,0,6,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88780 : Forces 14 118 13 [1,3,11,0,5,12,6,0,8,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step133876 : Forces 14 118 14 [1,3,11,0,5,0,6,12,8,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step133877 : Forces 14 118 14 [1,3,11,13,5,0,6,12,8,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step133878 : Forces 14 118 14 [1,3,11,0,5,13,6,12,8,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step133879 : Forces 14 118 14 [1,3,11,0,5,0,6,12,8,13,10,7,2] [] Required := by
  refine priced 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] ?_
  decide +kernel

theorem step88781 : Forces 14 118 13 [1,3,11,0,5,0,6,12,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step133876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133877⟩, True.intro⟩, step133878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88782 : Forces 14 118 13 [1,3,11,0,5,0,6,0,8,12,10,7,2] [] Required := by
  refine priced 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step50264 : Forces 14 118 12 [1,3,11,0,5,0,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step88778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88779⟩, True.intro⟩, step88780⟩, True.intro⟩, step88781⟩, True.intro⟩, step88782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50265 : Forces 14 118 12 [1,3,0,11,5,0,6,0,8,0,10,7,2] [] Required := by
  refine priced 10000 [(741,p 0x1b35492a520e4c831439882c518828c2),(370,p 0x1b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step50266 : Forces 14 118 12 [1,3,0,0,5,11,6,0,8,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step50267 : Forces 14 118 12 [1,3,0,0,5,0,6,11,8,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step50268 : Forces 14 118 12 [1,3,0,0,5,0,6,0,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27231 : Forces 14 118 11 [1,3,0,0,5,0,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step50263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50264⟩, step50265⟩, True.intro⟩, step50266⟩, True.intro⟩, step50267⟩, True.intro⟩, step50268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14217 : Forces 14 118 10 [1,3,0,0,5,0,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step27225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27226⟩, step27227⟩, True.intro⟩, step27228⟩, True.intro⟩, step27229⟩, True.intro⟩, step27230⟩, step27231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6779 : Forces 14 118 9 [1,3,0,0,5,0,6,0,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14217
  decide +kernel

theorem step27232 : Forces 14 118 11 [1,3,0,0,5,0,6,0,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50269 : Forces 14 118 12 [1,3,10,0,5,0,6,0,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step50270 : Forces 14 118 12 [1,3,10,11,5,0,6,0,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step50271 : Forces 14 118 12 [1,3,10,0,5,11,6,0,0,8,0,7,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad46d5290712830841478c41852082902),(454,p 0x366ad45d5290710830841478a41852082902),(227,p 0xd96b51544841c2908),(1819,p 0x2d6b264210)] ?_
  decide +kernel

theorem step88783 : Forces 14 118 13 [1,3,10,0,5,0,6,11,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step88784 : Forces 14 118 13 [1,3,10,12,5,0,6,11,0,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step88785 : Forces 14 118 13 [1,3,10,0,5,12,6,11,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step173794 : Forces 14 118 16 [1,3,10,0,5,0,6,11,12,8,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173795 : Forces 14 118 16 [1,3,10,15,5,0,6,11,12,8,0,7,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step173796 : Forces 14 118 16 [1,3,10,0,5,15,6,11,12,8,0,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step173797 : Forces 14 118 16 [1,3,10,0,5,0,6,11,12,8,15,7,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step161106 : Forces 14 118 15 [1,3,10,0,5,0,6,11,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step173794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173795⟩, True.intro⟩, step173796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133880 : Forces 14 118 14 [1,3,10,0,5,0,6,11,12,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161106
  decide +kernel

theorem step88786 : Forces 14 118 13 [1,3,10,0,5,0,6,11,12,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step133880
  decide +kernel

theorem step173798 : Forces 14 118 16 [1,3,10,0,5,0,6,11,0,8,12,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step173799 : Forces 14 118 16 [1,3,10,15,5,0,6,11,0,8,12,7,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step173800 : Forces 14 118 16 [1,3,10,0,5,15,6,11,0,8,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180851 : Forces 14 118 17 [1,3,10,0,5,0,6,11,15,8,12,7,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step180852 : Forces 14 118 17 [1,3,10,16,5,0,6,11,15,8,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step180853 : Forces 14 118 17 [1,3,10,0,5,16,6,11,15,8,12,7,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step173801 : Forces 14 118 16 [1,3,10,0,5,0,6,11,15,8,12,7,2] [] Required := by
  refine splitGap ?_ step180851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180852⟩, True.intro⟩, step180853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161107 : Forces 14 118 15 [1,3,10,0,5,0,6,11,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step173798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173799⟩, True.intro⟩, step173800⟩, True.intro⟩, True.intro⟩, step173801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133881 : Forces 14 118 14 [1,3,10,0,5,0,6,11,0,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step161107
  decide +kernel

theorem step88787 : Forces 14 118 13 [1,3,10,0,5,0,6,11,0,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step133881
  decide +kernel

theorem step50272 : Forces 14 118 12 [1,3,10,0,5,0,6,11,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step88783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88784⟩, True.intro⟩, step88785⟩, True.intro⟩, True.intro⟩, step88786⟩, True.intro⟩, step88787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88788 : Forces 14 118 13 [1,3,10,0,5,0,6,0,11,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step88789 : Forces 14 118 13 [1,3,10,12,5,0,6,0,11,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step173802 : Forces 14 118 16 [1,3,10,0,5,12,6,0,11,8,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173803 : Forces 14 118 16 [1,3,10,15,5,12,6,0,11,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step180854 : Forces 14 118 17 [1,3,10,0,5,12,6,15,11,8,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180855 : Forces 14 118 17 [1,3,10,16,5,12,6,15,11,8,0,7,2] [] Required := by
  refine collision 1 5 7 10 34 ?_
  decide +kernel

theorem step180856 : Forces 14 118 17 [1,3,10,0,5,12,6,15,11,8,16,7,2] [] Required := by
  refine collision 4 7 10 12 23 ?_
  decide +kernel

theorem step173804 : Forces 14 118 16 [1,3,10,0,5,12,6,15,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step180854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173805 : Forces 14 118 16 [1,3,10,0,5,12,6,0,11,8,15,7,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step161108 : Forces 14 118 15 [1,3,10,0,5,12,6,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step173802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173804⟩, True.intro⟩, True.intro⟩, step173805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133882 : Forces 14 118 14 [1,3,10,0,5,12,6,0,11,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161108
  decide +kernel

theorem step88790 : Forces 14 118 13 [1,3,10,0,5,12,6,0,11,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step133882
  decide +kernel

theorem step173806 : Forces 14 118 16 [1,3,10,0,5,0,6,12,11,8,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173807 : Forces 14 118 16 [1,3,10,15,5,0,6,12,11,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step180857 : Forces 14 118 17 [1,3,10,0,5,15,6,12,11,8,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180858 : Forces 14 118 17 [1,3,10,16,5,15,6,12,11,8,0,7,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step180859 : Forces 14 118 17 [1,3,10,0,5,15,6,12,11,8,16,7,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step173808 : Forces 14 118 16 [1,3,10,0,5,15,6,12,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step180857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173809 : Forces 14 118 16 [1,3,10,0,5,0,6,12,11,8,15,7,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step161109 : Forces 14 118 15 [1,3,10,0,5,0,6,12,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step173806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173807⟩, True.intro⟩, step173808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133883 : Forces 14 118 14 [1,3,10,0,5,0,6,12,11,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161109
  decide +kernel

theorem step88791 : Forces 14 118 13 [1,3,10,0,5,0,6,12,11,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step133883
  decide +kernel

theorem step88792 : Forces 14 118 13 [1,3,10,0,5,0,6,0,11,8,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step50273 : Forces 14 118 12 [1,3,10,0,5,0,6,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step88788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88789⟩, True.intro⟩, step88790⟩, True.intro⟩, step88791⟩, True.intro⟩, True.intro⟩, step88792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50274 : Forces 14 118 12 [1,3,10,0,5,0,6,0,0,8,11,7,2] [] Required := by
  refine priced 10001 [(455,p 0xdae520e44831468a41852082902),(454,p 0xbaa4a0e44831468a41852082902),(909,p 0xaa6420e3c73142908)] ?_
  decide +kernel

theorem step27233 : Forces 14 118 11 [1,3,10,0,5,0,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step50269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50270⟩, True.intro⟩, step50271⟩, True.intro⟩, step50272⟩, step50273⟩, True.intro⟩, step50274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27234 : Forces 14 118 11 [1,3,0,10,5,0,6,0,0,8,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8dae520e4c831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step50275 : Forces 14 118 12 [1,3,0,0,5,10,6,0,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step50276 : Forces 14 118 12 [1,3,11,0,5,10,6,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50277 : Forces 14 118 12 [1,3,0,11,5,10,6,0,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step88793 : Forces 14 118 13 [1,3,0,0,5,10,6,11,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step88794 : Forces 14 118 13 [1,3,12,0,5,10,6,11,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step88795 : Forces 14 118 13 [1,3,0,12,5,10,6,11,0,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step88796 : Forces 14 118 13 [1,3,0,0,5,10,6,11,12,8,0,7,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad4356916b40f34518828c2),(217,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step88797 : Forces 14 118 13 [1,3,0,0,5,10,6,11,0,8,12,7,2] [] Required := by
  refine collision 4 7 10 13 21 ?_
  decide +kernel

theorem step50278 : Forces 14 118 12 [1,3,0,0,5,10,6,11,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step88793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88794⟩, step88795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88796⟩, True.intro⟩, step88797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88798 : Forces 14 118 13 [1,3,0,0,5,10,6,0,11,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step88799 : Forces 14 118 13 [1,3,12,0,5,10,6,0,11,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step88800 : Forces 14 118 13 [1,3,0,12,5,10,6,0,11,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step88801 : Forces 14 118 13 [1,3,0,0,5,10,6,12,11,8,0,7,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad4356916b40f34518828c2),(217,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step88802 : Forces 14 118 13 [1,3,0,0,5,10,6,0,11,8,12,7,2] [] Required := by
  refine collision 4 7 10 13 21 ?_
  decide +kernel

theorem step50279 : Forces 14 118 12 [1,3,0,0,5,10,6,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step88798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88799⟩, step88800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88801⟩, True.intro⟩, True.intro⟩, step88802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50280 : Forces 14 118 12 [1,3,0,0,5,10,6,0,0,8,11,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x553210710830d1c318818c2),(1666,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step27235 : Forces 14 118 11 [1,3,0,0,5,10,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step50275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50276⟩, step50277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50278⟩, step50279⟩, True.intro⟩, step50280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50281 : Forces 14 118 12 [1,3,0,0,5,0,6,10,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step88803 : Forces 14 118 13 [1,3,11,0,5,0,6,10,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step88804 : Forces 14 118 13 [1,3,11,12,5,0,6,10,0,8,0,7,2] [] Required := by
  refine priced 10000 [(377,p 0x366ad46cc4a0524e4c83144188),(755,p 0x366ad454a4a0524e4483143188),(189,p 0x1b356a2a5250252722398a)] ?_
  decide +kernel

theorem step133884 : Forces 14 118 14 [1,3,11,0,5,12,6,10,0,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133885 : Forces 14 118 14 [1,3,11,13,5,12,6,10,0,8,0,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step133886 : Forces 14 118 14 [1,3,11,0,5,12,6,10,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step133887 : Forces 14 118 14 [1,3,11,0,5,12,6,10,0,8,13,7,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step88805 : Forces 14 118 13 [1,3,11,0,5,12,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step133884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133886⟩, True.intro⟩, step133887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133888 : Forces 14 118 14 [1,3,11,0,5,0,6,10,12,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step133889 : Forces 14 118 14 [1,3,11,13,5,0,6,10,12,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step184944 : Forces 14 118 18 [1,3,11,0,5,13,6,10,12,8,0,7,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184945 : Forces 14 118 18 [1,3,11,17,5,13,6,10,12,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step184946 : Forces 14 118 18 [1,3,11,0,5,13,6,10,12,8,17,7,2] [] Required := by
  refine collision 4 7 10 12 24 ?_
  decide +kernel

theorem step180860 : Forces 14 118 17 [1,3,11,0,5,13,6,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step184944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173810 : Forces 14 118 16 [1,3,11,0,5,13,6,10,12,8,0,7,2] [] Required := by
  refine advance 6 8 ?_ step180860
  decide +kernel

theorem step161110 : Forces 14 118 15 [1,3,11,0,5,13,6,10,12,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step173810
  decide +kernel

theorem step133890 : Forces 14 118 14 [1,3,11,0,5,13,6,10,12,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step161110
  decide +kernel

theorem step133891 : Forces 14 118 14 [1,3,11,0,5,0,6,10,12,8,13,7,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step88806 : Forces 14 118 13 [1,3,11,0,5,0,6,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step133888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133889⟩, True.intro⟩, step133890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133892 : Forces 14 118 14 [1,3,11,0,5,0,6,10,0,8,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step133893 : Forces 14 118 14 [1,3,11,13,5,0,6,10,0,8,12,7,2] [] Required := by
  refine collision 2 5 9 13 29 ?_
  decide +kernel

theorem step133894 : Forces 14 118 14 [1,3,11,0,5,13,6,10,0,8,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step133895 : Forces 14 118 14 [1,3,11,0,5,0,6,10,13,8,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88807 : Forces 14 118 13 [1,3,11,0,5,0,6,10,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step133892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133893⟩, True.intro⟩, step133894⟩, True.intro⟩, True.intro⟩, step133895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50282 : Forces 14 118 12 [1,3,11,0,5,0,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step88803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88804⟩, True.intro⟩, step88805⟩, True.intro⟩, True.intro⟩, step88806⟩, True.intro⟩, step88807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50283 : Forces 14 118 12 [1,3,0,11,5,0,6,10,0,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50284 : Forces 14 118 12 [1,3,0,0,5,11,6,10,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step50285 : Forces 14 118 12 [1,3,0,0,5,0,6,10,11,8,0,7,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48b5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step88808 : Forces 14 118 13 [1,3,0,0,5,0,6,10,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step88809 : Forces 14 118 13 [1,3,12,0,5,0,6,10,0,8,11,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step88810 : Forces 14 118 13 [1,3,0,12,5,0,6,10,0,8,11,7,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88811 : Forces 14 118 13 [1,3,0,0,5,12,6,10,0,8,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step88812 : Forces 14 118 13 [1,3,0,0,5,0,6,10,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50286 : Forces 14 118 12 [1,3,0,0,5,0,6,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step88808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88809⟩, step88810⟩, True.intro⟩, step88811⟩, True.intro⟩, True.intro⟩, step88812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27236 : Forces 14 118 11 [1,3,0,0,5,0,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step50281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50282⟩, step50283⟩, True.intro⟩, step50284⟩, True.intro⟩, True.intro⟩, step50285⟩, True.intro⟩, step50286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50287 : Forces 14 118 12 [1,3,0,0,5,0,6,0,10,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step88813 : Forces 14 118 13 [1,3,11,0,5,0,6,0,10,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step88814 : Forces 14 118 13 [1,3,11,12,5,0,6,0,10,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step88815 : Forces 14 118 13 [1,3,11,0,5,12,6,0,10,8,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step88816 : Forces 14 118 13 [1,3,11,0,5,0,6,12,10,8,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step88817 : Forces 14 118 13 [1,3,11,0,5,0,6,0,10,8,12,7,2] [] Required := by
  refine priced 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step50288 : Forces 14 118 12 [1,3,11,0,5,0,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step88813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88814⟩, True.intro⟩, step88815⟩, True.intro⟩, step88816⟩, True.intro⟩, True.intro⟩, step88817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50289 : Forces 14 118 12 [1,3,0,11,5,0,6,0,10,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step88818 : Forces 14 118 13 [1,3,0,0,5,11,6,0,10,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step88819 : Forces 14 118 13 [1,3,12,0,5,11,6,0,10,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step88820 : Forces 14 118 13 [1,3,0,12,5,11,6,0,10,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step88821 : Forces 14 118 13 [1,3,0,0,5,11,6,12,10,8,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step88822 : Forces 14 118 13 [1,3,0,0,5,11,6,0,10,8,12,7,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e250612828f2c518828c2),(277,p 0x2a520e210610828f2c518828c2),(834,p 0x890838b1c318818c2)] ?_
  decide +kernel

theorem step50290 : Forces 14 118 12 [1,3,0,0,5,11,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step88818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88819⟩, step88820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88821⟩, True.intro⟩, True.intro⟩, step88822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50291 : Forces 14 118 12 [1,3,0,0,5,0,6,11,10,8,0,7,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48b5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step50292 : Forces 14 118 12 [1,3,0,0,5,0,6,0,10,8,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step27237 : Forces 14 118 11 [1,3,0,0,5,0,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step50287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50288⟩, step50289⟩, True.intro⟩, step50290⟩, True.intro⟩, step50291⟩, True.intro⟩, True.intro⟩, step50292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27238 : Forces 14 118 11 [1,3,0,0,5,0,6,0,0,8,10,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step14218 : Forces 14 118 10 [1,3,0,0,5,0,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step27232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27233⟩, step27234⟩, True.intro⟩, step27235⟩, True.intro⟩, step27236⟩, step27237⟩, True.intro⟩, step27238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6780 : Forces 14 118 9 [1,3,0,0,5,0,6,0,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14218
  decide +kernel

theorem step27239 : Forces 14 118 11 [1,3,0,0,5,0,6,0,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27240 : Forces 14 118 11 [1,3,10,0,5,0,6,0,0,0,8,7,2] [] Required := by
  refine priced 10002 [(667,p 0x36ba64a0e44731458a41852082902),(1333,p 0x2eaa6420e3c63142908),(667,p 0x2e9a2420e3c63142908),(666,p 0xaa689083863182108)] ?_
  decide +kernel

theorem step27241 : Forces 14 118 11 [1,3,0,10,5,0,6,0,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27242 : Forces 14 118 11 [1,3,0,0,5,10,6,0,0,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step50293 : Forces 14 118 12 [1,3,0,0,5,0,6,10,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50294 : Forces 14 118 12 [1,3,11,0,5,0,6,10,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step50295 : Forces 14 118 12 [1,3,0,11,5,0,6,10,0,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50296 : Forces 14 118 12 [1,3,0,0,5,11,6,10,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step88823 : Forces 14 118 13 [1,3,0,0,5,0,6,10,11,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step88824 : Forces 14 118 13 [1,3,12,0,5,0,6,10,11,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step88825 : Forces 14 118 13 [1,3,0,12,5,0,6,10,11,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step88826 : Forces 14 118 13 [1,3,0,0,5,12,6,10,11,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step88827 : Forces 14 118 13 [1,3,0,0,5,0,6,10,11,12,8,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step50297 : Forces 14 118 12 [1,3,0,0,5,0,6,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step88823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88824⟩, step88825⟩, True.intro⟩, step88826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88828 : Forces 14 118 13 [1,3,0,0,5,0,6,10,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step88829 : Forces 14 118 13 [1,3,12,0,5,0,6,10,0,11,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step88830 : Forces 14 118 13 [1,3,0,12,5,0,6,10,0,11,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step88831 : Forces 14 118 13 [1,3,0,0,5,12,6,10,0,11,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step88832 : Forces 14 118 13 [1,3,0,0,5,0,6,10,12,11,8,7,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step50298 : Forces 14 118 12 [1,3,0,0,5,0,6,10,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step88828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88829⟩, step88830⟩, True.intro⟩, step88831⟩, True.intro⟩, True.intro⟩, step88832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27243 : Forces 14 118 11 [1,3,0,0,5,0,6,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step50293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50294⟩, step50295⟩, True.intro⟩, step50296⟩, True.intro⟩, True.intro⟩, step50297⟩, step50298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50299 : Forces 14 118 12 [1,3,0,0,5,0,6,0,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50300 : Forces 14 118 12 [1,3,11,0,5,0,6,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step88833 : Forces 14 118 13 [1,3,0,11,5,0,6,0,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step88834 : Forces 14 118 13 [1,3,12,11,5,0,6,0,10,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step88835 : Forces 14 118 13 [1,3,0,11,5,12,6,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step133896 : Forces 14 118 14 [1,3,0,11,5,0,6,12,10,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133897 : Forces 14 118 14 [1,3,13,11,5,0,6,12,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133898 : Forces 14 118 14 [1,3,0,11,5,13,6,12,10,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step133899 : Forces 14 118 14 [1,3,0,11,5,0,6,12,10,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step88836 : Forces 14 118 13 [1,3,0,11,5,0,6,12,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step133896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133897⟩, True.intro⟩, True.intro⟩, step133898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88837 : Forces 14 118 13 [1,3,0,11,5,0,6,0,10,12,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step50301 : Forces 14 118 12 [1,3,0,11,5,0,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step88833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88834⟩, True.intro⟩, True.intro⟩, step88835⟩, True.intro⟩, step88836⟩, True.intro⟩, step88837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50302 : Forces 14 118 12 [1,3,0,0,5,11,6,0,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step50303 : Forces 14 118 12 [1,3,0,0,5,0,6,11,10,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step50304 : Forces 14 118 12 [1,3,0,0,5,0,6,0,10,11,8,7,2] [] Required := by
  refine priced 10000 [(294,p 0x5ca41c990628f34518828c2),(294,p 0x5ca41c990628f2c518828c2),(294,p 0x54a41c890628d2c518828c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27244 : Forces 14 118 11 [1,3,0,0,5,0,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step50299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50300⟩, step50301⟩, True.intro⟩, step50302⟩, True.intro⟩, step50303⟩, True.intro⟩, step50304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27245 : Forces 14 118 11 [1,3,0,0,5,0,6,0,0,10,8,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step14219 : Forces 14 118 10 [1,3,0,0,5,0,6,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step27239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27240⟩, step27241⟩, True.intro⟩, step27242⟩, True.intro⟩, step27243⟩, step27244⟩, step27245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6781 : Forces 14 118 9 [1,3,0,0,5,0,6,0,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step14219
  decide +kernel

theorem step3030 : Forces 14 118 8 [1,3,0,0,5,0,0,6,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d282a990628f34518828c2),(2,p 0x6db6d529282688e628d24418820c2),(2,p 0x6db55325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3031 : Forces 14 118 8 [1,3,7,0,5,0,0,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(357,p 0x36db6c96941544831468a41852082902),(357,p 0x36db6b94941544831468a41852082902),(357,p 0x36db6b94941344831468a41852082902),(358,p 0x36daa99294113c63142108),(714,p 0x1b5d54c94a079a318a)] ?_
  decide +kernel

theorem step3032 : Forces 14 118 8 [1,3,0,7,5,0,0,6,0,0,0,0,2] [] Required := by
  refine priced 4999 [(345,p 0x36db6d9694154c8314398834518828c2),(172,p 0x36db6b9494134c831439882c518828c2)] ?_
  decide +kernel

end Pure14L118
