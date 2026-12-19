import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40308 : Forces 14 118 11 [1,6,0,0,8,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step77285 : Forces 14 118 12 [1,6,10,0,8,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77286 : Forces 14 118 12 [1,6,10,11,8,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step125259 : Forces 14 118 13 [1,6,10,0,8,11,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125260 : Forces 14 118 13 [1,6,10,12,8,11,9,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step125261 : Forces 14 118 13 [1,6,10,0,8,11,9,12,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step125262 : Forces 14 118 13 [1,6,10,0,8,11,9,0,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125263 : Forces 14 118 13 [1,6,10,0,8,11,9,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77287 : Forces 14 118 12 [1,6,10,0,8,11,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125261⟩, True.intro⟩, step125262⟩, step125263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125264 : Forces 14 118 13 [1,6,10,0,8,0,9,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step125265 : Forces 14 118 13 [1,6,10,12,8,0,9,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step125266 : Forces 14 118 13 [1,6,10,0,8,12,9,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125267 : Forces 14 118 13 [1,6,10,0,8,0,9,11,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125268 : Forces 14 118 13 [1,6,10,0,8,0,9,11,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77288 : Forces 14 118 12 [1,6,10,0,8,0,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125265⟩, True.intro⟩, step125266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125267⟩, step125268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125269 : Forces 14 118 13 [1,6,10,0,8,0,9,0,4,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step125270 : Forces 14 118 13 [1,6,10,12,8,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c99062873103186)] ?_
  decide +kernel

theorem step156937 : Forces 14 118 14 [1,6,10,0,8,12,9,0,4,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156938 : Forces 14 118 14 [1,6,10,13,8,12,9,0,4,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step156939 : Forces 14 118 14 [1,6,10,0,8,12,9,13,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step156940 : Forces 14 118 14 [1,6,10,0,8,12,9,0,4,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step125271 : Forces 14 118 13 [1,6,10,0,8,12,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step156937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156939⟩, True.intro⟩, True.intro⟩, step156940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125272 : Forces 14 118 13 [1,6,10,0,8,0,9,12,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step125273 : Forces 14 118 13 [1,6,10,0,8,0,9,0,4,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77289 : Forces 14 118 12 [1,6,10,0,8,0,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step125269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125270⟩, True.intro⟩, step125271⟩, True.intro⟩, step125272⟩, True.intro⟩, True.intro⟩, step125273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77290 : Forces 14 118 12 [1,6,10,0,8,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40309 : Forces 14 118 11 [1,6,10,0,8,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77286⟩, True.intro⟩, step77287⟩, True.intro⟩, step77288⟩, True.intro⟩, step77289⟩, step77290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77291 : Forces 14 118 12 [1,6,0,10,8,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77292 : Forces 14 118 12 [1,6,11,10,8,0,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step77293 : Forces 14 118 12 [1,6,0,10,8,11,9,0,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step125274 : Forces 14 118 13 [1,6,0,10,8,0,9,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125275 : Forces 14 118 13 [1,6,12,10,8,0,9,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step125276 : Forces 14 118 13 [1,6,0,10,8,12,9,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125277 : Forces 14 118 13 [1,6,0,10,8,0,9,11,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step125278 : Forces 14 118 13 [1,6,0,10,8,0,9,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77294 : Forces 14 118 12 [1,6,0,10,8,0,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125275⟩, True.intro⟩, True.intro⟩, step125276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125277⟩, step125278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77295 : Forces 14 118 12 [1,6,0,10,8,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step125279 : Forces 14 118 13 [1,6,0,10,8,0,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125280 : Forces 14 118 13 [1,6,12,10,8,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step156941 : Forces 14 118 14 [1,6,0,10,8,12,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156942 : Forces 14 118 14 [1,6,13,10,8,12,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step179958 : Forces 14 118 16 [1,6,0,10,8,12,9,13,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step179959 : Forces 14 118 16 [1,6,15,10,8,12,9,13,4,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step179960 : Forces 14 118 16 [1,6,0,10,8,12,9,13,4,15,11,3,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step171948 : Forces 14 118 15 [1,6,0,10,8,12,9,13,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step179958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156943 : Forces 14 118 14 [1,6,0,10,8,12,9,13,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171948
  decide +kernel

theorem step156944 : Forces 14 118 14 [1,6,0,10,8,12,9,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step125281 : Forces 14 118 13 [1,6,0,10,8,12,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156943⟩, True.intro⟩, step156944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125282 : Forces 14 118 13 [1,6,0,10,8,0,9,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125283 : Forces 14 118 13 [1,6,0,10,8,0,9,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77296 : Forces 14 118 12 [1,6,0,10,8,0,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125280⟩, True.intro⟩, True.intro⟩, step125281⟩, True.intro⟩, step125282⟩, True.intro⟩, step125283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40310 : Forces 14 118 11 [1,6,0,10,8,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77292⟩, True.intro⟩, True.intro⟩, step77293⟩, True.intro⟩, step77294⟩, True.intro⟩, step77295⟩, step77296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77297 : Forces 14 118 12 [1,6,0,0,8,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step77298 : Forces 14 118 12 [1,6,11,0,8,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step77299 : Forces 14 118 12 [1,6,0,11,8,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step77300 : Forces 14 118 12 [1,6,0,0,8,10,9,11,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step125284 : Forces 14 118 13 [1,6,0,0,8,10,9,0,4,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step125285 : Forces 14 118 13 [1,6,12,0,8,10,9,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step125286 : Forces 14 118 13 [1,6,0,12,8,10,9,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125287 : Forces 14 118 13 [1,6,0,0,8,10,9,12,4,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step125288 : Forces 14 118 13 [1,6,0,0,8,10,9,0,4,11,12,3,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step77301 : Forces 14 118 12 [1,6,0,0,8,10,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step125284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125285⟩, step125286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125287⟩, True.intro⟩, True.intro⟩, step125288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125289 : Forces 14 118 13 [1,6,0,0,8,10,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125290 : Forces 14 118 13 [1,6,12,0,8,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step156945 : Forces 14 118 14 [1,6,0,12,8,10,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156946 : Forces 14 118 14 [1,6,13,12,8,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step179961 : Forces 14 118 16 [1,6,0,12,8,10,9,13,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step179962 : Forces 14 118 16 [1,6,15,12,8,10,9,13,4,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step179963 : Forces 14 118 16 [1,6,0,12,8,10,9,13,4,15,11,3,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step171949 : Forces 14 118 15 [1,6,0,12,8,10,9,13,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step179961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156947 : Forces 14 118 14 [1,6,0,12,8,10,9,13,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171949
  decide +kernel

theorem step156948 : Forces 14 118 14 [1,6,0,12,8,10,9,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step125291 : Forces 14 118 13 [1,6,0,12,8,10,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156947⟩, True.intro⟩, step156948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125292 : Forces 14 118 13 [1,6,0,0,8,10,9,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125293 : Forces 14 118 13 [1,6,0,0,8,10,9,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77302 : Forces 14 118 12 [1,6,0,0,8,10,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125290⟩, step125291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125292⟩, True.intro⟩, step125293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40311 : Forces 14 118 11 [1,6,0,0,8,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77298⟩, step77299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77300⟩, True.intro⟩, step77301⟩, step77302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77303 : Forces 14 118 12 [1,6,0,0,8,0,9,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step125294 : Forces 14 118 13 [1,6,11,0,8,0,9,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step125295 : Forces 14 118 13 [1,6,11,12,8,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step125296 : Forces 14 118 13 [1,6,11,0,8,12,9,10,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c78c41852082902),(1,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step125297 : Forces 14 118 13 [1,6,11,0,8,0,9,10,4,12,0,3,2] [] Required := by
  refine priced 10001 [(500,p 0xd9ab50d5a46ad054931478c41852082902),(167,p 0xd9ab50d5a45ad04c831468a41852082902),(333,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step125298 : Forces 14 118 13 [1,6,11,0,8,0,9,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step77304 : Forces 14 118 12 [1,6,11,0,8,0,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125295⟩, True.intro⟩, step125296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125297⟩, step125298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77305 : Forces 14 118 12 [1,6,0,11,8,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step77306 : Forces 14 118 12 [1,6,0,0,8,11,9,10,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step77307 : Forces 14 118 12 [1,6,0,0,8,0,9,10,4,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step77308 : Forces 14 118 12 [1,6,0,0,8,0,9,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40312 : Forces 14 118 11 [1,6,0,0,8,0,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77304⟩, step77305⟩, True.intro⟩, step77306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77307⟩, step77308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40313 : Forces 14 118 11 [1,6,0,0,8,0,9,0,4,10,0,3,2] [] Required := by
  refine priced 9997 [(120,p 0x6cd5a86ad264a41ca92628f34518828c2),(482,p 0x6cd5a86ad254a41c990628f2c518828c2),(241,p 0x6cd5a86ad254a41c990628d2c518828c2),(241,p 0x6cd5a86ad254a41c98e628d2c418820c2),(603,p 0x631818c6)] ?_
  decide +kernel

theorem step77309 : Forces 14 118 12 [1,6,0,0,8,0,9,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step125299 : Forces 14 118 13 [1,6,11,0,8,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step125300 : Forces 14 118 13 [1,6,11,12,8,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35492a4a0e4473143188),(2000,p 0xa94a49321071e318a)] ?_
  decide +kernel

theorem step171950 : Forces 14 118 15 [1,6,11,0,8,12,9,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step184407 : Forces 14 118 17 [1,6,11,14,8,12,9,0,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184408 : Forces 14 118 17 [1,6,11,14,8,12,9,16,4,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step184409 : Forces 14 118 17 [1,6,11,14,8,12,9,0,4,16,10,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step179964 : Forces 14 118 16 [1,6,11,14,8,12,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184408⟩, True.intro⟩, step184409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171951 : Forces 14 118 15 [1,6,11,14,8,12,9,0,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179964
  decide +kernel

theorem step171952 : Forces 14 118 15 [1,6,11,0,8,12,9,14,4,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step171953 : Forces 14 118 15 [1,6,11,0,8,12,9,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step156949 : Forces 14 118 14 [1,6,11,0,8,12,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171952⟩, True.intro⟩, step171953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125301 : Forces 14 118 13 [1,6,11,0,8,12,9,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156949
  decide +kernel

theorem step125302 : Forces 14 118 13 [1,6,11,0,8,0,9,12,4,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step125303 : Forces 14 118 13 [1,6,11,0,8,0,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step77310 : Forces 14 118 12 [1,6,11,0,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125300⟩, True.intro⟩, step125301⟩, True.intro⟩, step125302⟩, True.intro⟩, step125303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125304 : Forces 14 118 13 [1,6,0,11,8,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125305 : Forces 14 118 13 [1,6,12,11,8,0,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step171954 : Forces 14 118 15 [1,6,0,11,8,12,9,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171955 : Forces 14 118 15 [1,6,14,11,8,12,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step184410 : Forces 14 118 17 [1,6,0,11,8,12,9,14,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184411 : Forces 14 118 17 [1,6,16,11,8,12,9,14,4,0,10,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step184412 : Forces 14 118 17 [1,6,0,11,8,12,9,14,4,16,10,3,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step179965 : Forces 14 118 16 [1,6,0,11,8,12,9,14,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171956 : Forces 14 118 15 [1,6,0,11,8,12,9,14,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179965
  decide +kernel

theorem step171957 : Forces 14 118 15 [1,6,0,11,8,12,9,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step156950 : Forces 14 118 14 [1,6,0,11,8,12,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171956⟩, True.intro⟩, step171957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125306 : Forces 14 118 13 [1,6,0,11,8,12,9,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156950
  decide +kernel

theorem step171958 : Forces 14 118 15 [1,6,0,11,8,0,9,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171959 : Forces 14 118 15 [1,6,14,11,8,0,9,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step186240 : Forces 14 118 18 [1,6,0,11,8,14,9,12,4,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186241 : Forces 14 118 18 [1,6,17,11,8,14,9,12,4,0,10,3,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step186242 : Forces 14 118 18 [1,6,0,11,8,14,9,12,4,17,10,3,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step184413 : Forces 14 118 17 [1,6,0,11,8,14,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step186240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179966 : Forces 14 118 16 [1,6,0,11,8,14,9,12,4,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step184413
  decide +kernel

theorem step171960 : Forces 14 118 15 [1,6,0,11,8,14,9,12,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179966
  decide +kernel

theorem step171961 : Forces 14 118 15 [1,6,0,11,8,0,9,12,4,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step156951 : Forces 14 118 14 [1,6,0,11,8,0,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171959⟩, True.intro⟩, True.intro⟩, step171960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125307 : Forces 14 118 13 [1,6,0,11,8,0,9,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156951
  decide +kernel

theorem step125308 : Forces 14 118 13 [1,6,0,11,8,0,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77311 : Forces 14 118 12 [1,6,0,11,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125305⟩, True.intro⟩, True.intro⟩, step125306⟩, True.intro⟩, step125307⟩, True.intro⟩, step125308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125309 : Forces 14 118 13 [1,6,0,0,8,11,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125310 : Forces 14 118 13 [1,6,12,0,8,11,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step125311 : Forces 14 118 13 [1,6,0,12,8,11,9,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step171962 : Forces 14 118 15 [1,6,0,0,8,11,9,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step171963 : Forces 14 118 15 [1,6,14,0,8,11,9,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step186243 : Forces 14 118 18 [1,6,0,14,8,11,9,12,4,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186756 : Forces 14 118 19 [1,6,17,14,8,11,9,12,4,0,10,3,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e),(2,p 0x6ca5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step186757 : Forces 14 118 19 [1,6,17,14,8,11,9,12,4,18,10,3,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step186244 : Forces 14 118 18 [1,6,17,14,8,11,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step186756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186245 : Forces 14 118 18 [1,6,0,14,8,11,9,12,4,17,10,3,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step184414 : Forces 14 118 17 [1,6,0,14,8,11,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step186243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179967 : Forces 14 118 16 [1,6,0,14,8,11,9,12,4,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step184414
  decide +kernel

theorem step171964 : Forces 14 118 15 [1,6,0,14,8,11,9,12,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179967
  decide +kernel

theorem step171965 : Forces 14 118 15 [1,6,0,0,8,11,9,12,4,14,10,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step156952 : Forces 14 118 14 [1,6,0,0,8,11,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171963⟩, step171964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125312 : Forces 14 118 13 [1,6,0,0,8,11,9,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156952
  decide +kernel

theorem step125313 : Forces 14 118 13 [1,6,0,0,8,11,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step77312 : Forces 14 118 12 [1,6,0,0,8,11,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125310⟩, step125311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125312⟩, True.intro⟩, step125313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77313 : Forces 14 118 12 [1,6,0,0,8,0,9,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77314 : Forces 14 118 12 [1,6,0,0,8,0,9,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40314 : Forces 14 118 11 [1,6,0,0,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77310⟩, step77311⟩, True.intro⟩, step77312⟩, True.intro⟩, step77313⟩, True.intro⟩, step77314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21623 : Forces 14 118 10 [1,6,0,0,8,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40309⟩, step40310⟩, True.intro⟩, step40311⟩, True.intro⟩, step40312⟩, True.intro⟩, step40313⟩, step40314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40315 : Forces 14 118 11 [1,6,0,0,8,0,0,9,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step77315 : Forces 14 118 12 [1,6,10,0,8,0,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step77316 : Forces 14 118 12 [1,6,10,11,8,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x36d9aa48d520aa6498a1cc40c61863083182),(953,p 0x36a94a48a52099e318a),(476,p 0x1b54a52489a318a)] ?_
  decide +kernel

theorem step125314 : Forces 14 118 13 [1,6,10,0,8,11,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step125315 : Forces 14 118 13 [1,6,10,12,8,11,0,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa48b520a92730939439c8),(257,p 0x6d529492639cc),(512,p 0x1b54a52439ce)] ?_
  decide +kernel

theorem step171966 : Forces 14 118 15 [1,6,10,0,8,11,12,9,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step171967 : Forces 14 118 15 [1,6,10,14,8,11,12,9,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step171968 : Forces 14 118 15 [1,6,10,0,8,11,12,9,4,14,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a078c41862083102),(370,p 0xd5ac2108)] ?_
  decide +kernel

theorem step171969 : Forces 14 118 15 [1,6,10,0,8,11,12,9,4,0,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step156953 : Forces 14 118 14 [1,6,10,0,8,11,12,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step171966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171968⟩, step171969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125316 : Forces 14 118 13 [1,6,10,0,8,11,12,9,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step156953
  decide +kernel

theorem step125317 : Forces 14 118 13 [1,6,10,0,8,11,0,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125318 : Forces 14 118 13 [1,6,10,0,8,11,0,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77317 : Forces 14 118 12 [1,6,10,0,8,11,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125315⟩, True.intro⟩, True.intro⟩, step125316⟩, True.intro⟩, True.intro⟩, step125317⟩, step125318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125319 : Forces 14 118 13 [1,6,10,0,8,0,11,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step125320 : Forces 14 118 13 [1,6,10,12,8,0,11,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step125321 : Forces 14 118 13 [1,6,10,0,8,12,11,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125322 : Forces 14 118 13 [1,6,10,0,8,0,11,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125323 : Forces 14 118 13 [1,6,10,0,8,0,11,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77318 : Forces 14 118 12 [1,6,10,0,8,0,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125320⟩, True.intro⟩, step125321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125322⟩, step125323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77319 : Forces 14 118 12 [1,6,10,0,8,0,0,9,4,11,0,3,2] [] Required := by
  refine priced 10003 [(149,p 0x366ad435691ab41554931488c41862083102),(597,p 0x366ad435691ab4154c931478c41852082902),(150,p 0x1b356a16b4954c831468a41852082902)] ?_
  decide +kernel

theorem step77320 : Forces 14 118 12 [1,6,10,0,8,0,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40316 : Forces 14 118 11 [1,6,10,0,8,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77316⟩, True.intro⟩, step77317⟩, step77318⟩, True.intro⟩, True.intro⟩, step77319⟩, step77320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77321 : Forces 14 118 12 [1,6,0,10,8,0,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step77322 : Forces 14 118 12 [1,6,11,10,8,0,0,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step77323 : Forces 14 118 12 [1,6,0,10,8,11,0,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x36d9aa48d520a92730939449c834618830c2),(430,p 0x36d9aa48d520a92730939441c834618830c2),(107,p 0x6d529492639cc2c418820c2),(215,p 0x1ab58739c18c6)] ?_
  decide +kernel

theorem step125324 : Forces 14 118 13 [1,6,0,10,8,0,11,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125325 : Forces 14 118 13 [1,6,12,10,8,0,11,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step125326 : Forces 14 118 13 [1,6,0,10,8,12,11,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125327 : Forces 14 118 13 [1,6,0,10,8,0,11,9,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step171970 : Forces 14 118 15 [1,6,0,10,8,0,11,9,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171971 : Forces 14 118 15 [1,6,14,10,8,0,11,9,4,0,12,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step184415 : Forces 14 118 17 [1,6,0,10,8,14,11,9,4,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184416 : Forces 14 118 17 [1,6,16,10,8,14,11,9,4,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 34 ?_
  decide +kernel

theorem step184417 : Forces 14 118 17 [1,6,0,10,8,14,11,9,4,16,12,3,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step179968 : Forces 14 118 16 [1,6,0,10,8,14,11,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step184415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171972 : Forces 14 118 15 [1,6,0,10,8,14,11,9,4,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179968
  decide +kernel

theorem step171973 : Forces 14 118 15 [1,6,0,10,8,0,11,9,4,14,12,3,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step156954 : Forces 14 118 14 [1,6,0,10,8,0,11,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step171970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171971⟩, True.intro⟩, True.intro⟩, step171972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125328 : Forces 14 118 13 [1,6,0,10,8,0,11,9,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step156954
  decide +kernel

theorem step77324 : Forces 14 118 12 [1,6,0,10,8,0,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125325⟩, True.intro⟩, True.intro⟩, step125326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125327⟩, step125328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77325 : Forces 14 118 12 [1,6,0,10,8,0,0,9,4,11,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0x366ad435691ab417548314398834518828c2),(566,p 0x366ad4356916b4154c8314398834518828c2),(188,p 0x366ad4356916b4154c831431882c518828c2),(378,p 0x3c631818c6)] ?_
  decide +kernel

theorem step77326 : Forces 14 118 12 [1,6,0,10,8,0,0,9,4,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35491aa4154c8314398834518828c2),(2308,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40317 : Forces 14 118 11 [1,6,0,10,8,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77322⟩, True.intro⟩, True.intro⟩, step77323⟩, step77324⟩, True.intro⟩, True.intro⟩, step77325⟩, step77326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77327 : Forces 14 118 12 [1,6,0,0,8,10,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step77328 : Forces 14 118 12 [1,6,11,0,8,10,0,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step77329 : Forces 14 118 12 [1,6,0,11,8,10,0,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x36d9aa48d520a92730939449c834618830c2),(430,p 0x36d9aa48d520a92730939441c834618830c2),(107,p 0x6d529492639cc2c418820c2),(215,p 0x1ab58739c18c6)] ?_
  decide +kernel

theorem step77330 : Forces 14 118 12 [1,6,0,0,8,10,11,9,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step77331 : Forces 14 118 12 [1,6,0,0,8,10,0,9,4,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step77332 : Forces 14 118 12 [1,6,0,0,8,10,0,9,4,0,11,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a1073891c318818c2),(1111,p 0x1ce71218c6),(371,p 0x1218c6)] ?_
  decide +kernel

theorem step40318 : Forces 14 118 11 [1,6,0,0,8,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77328⟩, step77329⟩, True.intro⟩, True.intro⟩, step77330⟩, True.intro⟩, True.intro⟩, step77331⟩, step77332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77333 : Forces 14 118 12 [1,6,0,0,8,0,10,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step125329 : Forces 14 118 13 [1,6,11,0,8,0,10,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step125330 : Forces 14 118 13 [1,6,11,12,8,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step125331 : Forces 14 118 13 [1,6,11,0,8,12,10,9,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c78c41852082902),(1,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step125332 : Forces 14 118 13 [1,6,11,0,8,0,10,9,4,12,0,3,2] [] Required := by
  refine priced 10001 [(500,p 0xd9ab50d5a46ad054931478c41852082902),(167,p 0xd9ab50d5a45ad04c831468a41852082902),(333,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step125333 : Forces 14 118 13 [1,6,11,0,8,0,10,9,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step77334 : Forces 14 118 12 [1,6,11,0,8,0,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125330⟩, True.intro⟩, step125331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125332⟩, step125333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77335 : Forces 14 118 12 [1,6,0,11,8,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step77336 : Forces 14 118 12 [1,6,0,0,8,11,10,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step77337 : Forces 14 118 12 [1,6,0,0,8,0,10,9,4,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step77338 : Forces 14 118 12 [1,6,0,0,8,0,10,9,4,0,11,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa40a51c992628f2c518828c2),(666,p 0x54a52468c628b1c318818c2),(2000,p 0x18c61218c6)] ?_
  decide +kernel

theorem step40319 : Forces 14 118 11 [1,6,0,0,8,0,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77334⟩, step77335⟩, True.intro⟩, step77336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77337⟩, step77338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40320 : Forces 14 118 11 [1,6,0,0,8,0,0,9,4,10,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step40321 : Forces 14 118 11 [1,6,0,0,8,0,0,9,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21624 : Forces 14 118 10 [1,6,0,0,8,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40316⟩, step40317⟩, True.intro⟩, step40318⟩, step40319⟩, True.intro⟩, True.intro⟩, step40320⟩, step40321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21625 : Forces 14 118 10 [1,6,0,0,8,0,0,0,4,9,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a4daaa92628f34518828c2),(1,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0xd9ab50d5a4aaa98e628d2c518828c2),(2,p 0x3c631818c6)] ?_
  decide +kernel

end Pure14L118
