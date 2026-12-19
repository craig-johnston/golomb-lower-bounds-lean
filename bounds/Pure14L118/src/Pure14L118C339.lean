import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30303 : Forces 14 118 11 [1,3,0,0,9,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55917 : Forces 14 118 12 [1,3,10,0,9,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step55918 : Forces 14 118 12 [1,3,10,11,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(189,p 0x6db35492a520e4c83143988),(377,p 0x6db31492a520e4c83143988),(189,p 0x6db31492a520e4c73143988),(94,p 0x36d94a493250722398a),(283,p 0x36c94a493250722398a),(283,p 0x36c94a49325071e398a),(94,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step96284 : Forces 14 118 13 [1,3,10,0,9,11,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step96285 : Forces 14 118 13 [1,3,10,12,9,11,7,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step96286 : Forces 14 118 13 [1,3,10,0,9,11,7,12,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step174955 : Forces 14 118 16 [1,3,10,0,9,11,7,0,5,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174956 : Forces 14 118 16 [1,3,10,15,9,11,7,0,5,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step174957 : Forces 14 118 16 [1,3,10,0,9,11,7,15,5,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step174958 : Forces 14 118 16 [1,3,10,0,9,11,7,0,5,12,15,6,2] [] Required := by
  refine collision 4 7 9 11 27 ?_
  decide +kernel

theorem step163985 : Forces 14 118 15 [1,3,10,0,9,11,7,0,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step174955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174957⟩, True.intro⟩, True.intro⟩, step174958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138066 : Forces 14 118 14 [1,3,10,0,9,11,7,0,5,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163985
  decide +kernel

theorem step96287 : Forces 14 118 13 [1,3,10,0,9,11,7,0,5,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138066
  decide +kernel

theorem step96288 : Forces 14 118 13 [1,3,10,0,9,11,7,0,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step55919 : Forces 14 118 12 [1,3,10,0,9,11,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96286⟩, True.intro⟩, step96287⟩, step96288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96289 : Forces 14 118 13 [1,3,10,0,9,0,7,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step96290 : Forces 14 118 13 [1,3,10,12,9,0,7,11,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step96291 : Forces 14 118 13 [1,3,10,0,9,12,7,11,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step96292 : Forces 14 118 13 [1,3,10,0,9,0,7,11,5,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step96293 : Forces 14 118 13 [1,3,10,0,9,0,7,11,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step55920 : Forces 14 118 12 [1,3,10,0,9,0,7,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96290⟩, True.intro⟩, step96291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96292⟩, step96293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96294 : Forces 14 118 13 [1,3,10,0,9,0,7,0,5,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step96295 : Forces 14 118 13 [1,3,10,12,9,0,7,0,5,11,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5a86ad254a41c99062873103186),(588,p 0x366ad431692a520e4473143188),(589,p 0x8420318c)] ?_
  decide +kernel

theorem step174959 : Forces 14 118 16 [1,3,10,0,9,12,7,0,5,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174960 : Forces 14 118 16 [1,3,10,15,9,12,7,0,5,11,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step185222 : Forces 14 118 18 [1,3,10,0,9,12,7,15,5,11,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185223 : Forces 14 118 18 [1,3,10,17,9,12,7,15,5,11,0,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step185224 : Forces 14 118 18 [1,3,10,0,9,12,7,15,5,11,17,6,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step181569 : Forces 14 118 17 [1,3,10,0,9,12,7,15,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step185222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174961 : Forces 14 118 16 [1,3,10,0,9,12,7,15,5,11,0,6,2] [] Required := by
  refine advance 8 10 ?_ step181569
  decide +kernel

theorem step174962 : Forces 14 118 16 [1,3,10,0,9,12,7,0,5,11,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step163986 : Forces 14 118 15 [1,3,10,0,9,12,7,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step174959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174961⟩, True.intro⟩, True.intro⟩, step174962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138067 : Forces 14 118 14 [1,3,10,0,9,12,7,0,5,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163986
  decide +kernel

theorem step96296 : Forces 14 118 13 [1,3,10,0,9,12,7,0,5,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138067
  decide +kernel

theorem step96297 : Forces 14 118 13 [1,3,10,0,9,0,7,12,5,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step96298 : Forces 14 118 13 [1,3,10,0,9,0,7,0,5,11,12,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step55921 : Forces 14 118 12 [1,3,10,0,9,0,7,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step96294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96295⟩, True.intro⟩, step96296⟩, True.intro⟩, step96297⟩, True.intro⟩, True.intro⟩, step96298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96299 : Forces 14 118 13 [1,3,10,0,9,0,7,0,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step96300 : Forces 14 118 13 [1,3,10,12,9,0,7,0,5,0,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d492a4a0e4473143188),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step96301 : Forces 14 118 13 [1,3,10,0,9,12,7,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step96302 : Forces 14 118 13 [1,3,10,0,9,0,7,12,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step96303 : Forces 14 118 13 [1,3,10,0,9,0,7,0,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55922 : Forces 14 118 12 [1,3,10,0,9,0,7,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step96299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96300⟩, True.intro⟩, step96301⟩, True.intro⟩, step96302⟩, True.intro⟩, step96303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30304 : Forces 14 118 11 [1,3,10,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55918⟩, True.intro⟩, step55919⟩, True.intro⟩, step55920⟩, True.intro⟩, step55921⟩, step55922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55923 : Forces 14 118 12 [1,3,0,10,9,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55924 : Forces 14 118 12 [1,3,11,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(189,p 0x6db35492a520e4c83143988),(377,p 0x6db31492a520e4c83143988),(189,p 0x6db31492a520e4c73143988),(94,p 0x36d94a493250722398a),(283,p 0x36c94a493250722398a),(283,p 0x36c94a49325071e398a),(94,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step96304 : Forces 14 118 13 [1,3,0,10,9,11,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step96305 : Forces 14 118 13 [1,3,12,10,9,11,7,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step96306 : Forces 14 118 13 [1,3,0,10,9,11,7,12,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step96307 : Forces 14 118 13 [1,3,0,10,9,11,7,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96308 : Forces 14 118 13 [1,3,0,10,9,11,7,0,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step55925 : Forces 14 118 12 [1,3,0,10,9,11,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96306⟩, True.intro⟩, step96307⟩, step96308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96309 : Forces 14 118 13 [1,3,0,10,9,0,7,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step96310 : Forces 14 118 13 [1,3,12,10,9,0,7,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step96311 : Forces 14 118 13 [1,3,0,10,9,12,7,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step96312 : Forces 14 118 13 [1,3,0,10,9,0,7,11,5,12,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step96313 : Forces 14 118 13 [1,3,0,10,9,0,7,11,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step55926 : Forces 14 118 12 [1,3,0,10,9,0,7,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96310⟩, True.intro⟩, True.intro⟩, step96311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96312⟩, step96313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55927 : Forces 14 118 12 [1,3,0,10,9,0,7,0,5,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step55928 : Forces 14 118 12 [1,3,0,10,9,0,7,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step30305 : Forces 14 118 11 [1,3,0,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55924⟩, True.intro⟩, True.intro⟩, step55925⟩, True.intro⟩, step55926⟩, True.intro⟩, step55927⟩, step55928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55929 : Forces 14 118 12 [1,3,0,0,9,10,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step96314 : Forces 14 118 13 [1,3,11,0,9,10,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step96315 : Forces 14 118 13 [1,3,11,12,9,10,7,0,5,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step96316 : Forces 14 118 13 [1,3,11,0,9,10,7,12,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step96317 : Forces 14 118 13 [1,3,11,0,9,10,7,0,5,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step138068 : Forces 14 118 14 [1,3,11,0,9,10,7,0,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step138069 : Forces 14 118 14 [1,3,11,13,9,10,7,0,5,0,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a948389418420a),(1,p 0x4210)] ?_
  decide +kernel

theorem step138070 : Forces 14 118 14 [1,3,11,0,9,10,7,13,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step138071 : Forces 14 118 14 [1,3,11,0,9,10,7,0,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96318 : Forces 14 118 13 [1,3,11,0,9,10,7,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step138068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138070⟩, True.intro⟩, step138071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55930 : Forces 14 118 12 [1,3,11,0,9,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96316⟩, True.intro⟩, step96317⟩, step96318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96319 : Forces 14 118 13 [1,3,0,11,9,10,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step96320 : Forces 14 118 13 [1,3,12,11,9,10,7,0,5,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step96321 : Forces 14 118 13 [1,3,0,11,9,10,7,12,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step96322 : Forces 14 118 13 [1,3,0,11,9,10,7,0,5,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96323 : Forces 14 118 13 [1,3,0,11,9,10,7,0,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step55931 : Forces 14 118 12 [1,3,0,11,9,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96321⟩, True.intro⟩, step96322⟩, step96323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55932 : Forces 14 118 12 [1,3,0,0,9,10,7,11,5,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0xdb66a92294814a38f2c518828c2),(2,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step96324 : Forces 14 118 13 [1,3,0,0,9,10,7,0,5,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96325 : Forces 14 118 13 [1,3,12,0,9,10,7,0,5,11,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step96326 : Forces 14 118 13 [1,3,0,12,9,10,7,0,5,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96327 : Forces 14 118 13 [1,3,0,0,9,10,7,12,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step138072 : Forces 14 118 14 [1,3,0,0,9,10,7,0,5,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step138073 : Forces 14 118 14 [1,3,13,0,9,10,7,0,5,11,12,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step138074 : Forces 14 118 14 [1,3,0,13,9,10,7,0,5,11,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step138075 : Forces 14 118 14 [1,3,0,0,9,10,7,13,5,11,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step96328 : Forces 14 118 13 [1,3,0,0,9,10,7,0,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step138072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138073⟩, step138074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55933 : Forces 14 118 12 [1,3,0,0,9,10,7,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step96324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96325⟩, step96326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96327⟩, True.intro⟩, True.intro⟩, step96328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55934 : Forces 14 118 12 [1,3,0,0,9,10,7,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step30306 : Forces 14 118 11 [1,3,0,0,9,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55930⟩, step55931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55932⟩, True.intro⟩, step55933⟩, step55934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55935 : Forces 14 118 12 [1,3,0,0,9,0,7,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step55936 : Forces 14 118 12 [1,3,11,0,9,0,7,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step96329 : Forces 14 118 13 [1,3,0,11,9,0,7,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step96330 : Forces 14 118 13 [1,3,12,11,9,0,7,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step96331 : Forces 14 118 13 [1,3,0,11,9,12,7,10,5,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520528e34518828c2),(217,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step96332 : Forces 14 118 13 [1,3,0,11,9,0,7,10,5,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96333 : Forces 14 118 13 [1,3,0,11,9,0,7,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step55937 : Forces 14 118 12 [1,3,0,11,9,0,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96330⟩, True.intro⟩, True.intro⟩, step96331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96332⟩, step96333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55938 : Forces 14 118 12 [1,3,0,0,9,11,7,10,5,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0xdb66a92294814a38f2c518828c2),(2,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step55939 : Forces 14 118 12 [1,3,0,0,9,0,7,10,5,11,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x1b356a1ab48c5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step55940 : Forces 14 118 12 [1,3,0,0,9,0,7,10,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30307 : Forces 14 118 11 [1,3,0,0,9,0,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55936⟩, step55937⟩, True.intro⟩, step55938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55939⟩, step55940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55941 : Forces 14 118 12 [1,3,0,0,9,0,7,0,5,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55942 : Forces 14 118 12 [1,3,11,0,9,0,7,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step55943 : Forces 14 118 12 [1,3,0,11,9,0,7,0,5,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step96334 : Forces 14 118 13 [1,3,0,0,9,11,7,0,5,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96335 : Forces 14 118 13 [1,3,12,0,9,11,7,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96336 : Forces 14 118 13 [1,3,0,12,9,11,7,0,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96337 : Forces 14 118 13 [1,3,0,0,9,11,7,12,5,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step96338 : Forces 14 118 13 [1,3,0,0,9,11,7,0,5,10,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step55944 : Forces 14 118 12 [1,3,0,0,9,11,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step96334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96335⟩, step96336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96337⟩, True.intro⟩, True.intro⟩, step96338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55945 : Forces 14 118 12 [1,3,0,0,9,0,7,11,5,10,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x1b356a1ab48c5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step55946 : Forces 14 118 12 [1,3,0,0,9,0,7,0,5,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c88e628d24418820c2)] ?_
  decide +kernel

theorem step30308 : Forces 14 118 11 [1,3,0,0,9,0,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step55941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55942⟩, step55943⟩, True.intro⟩, step55944⟩, True.intro⟩, step55945⟩, True.intro⟩, True.intro⟩, step55946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55947 : Forces 14 118 12 [1,3,0,0,9,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step96339 : Forces 14 118 13 [1,3,11,0,9,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step96340 : Forces 14 118 13 [1,3,11,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d492a4a0e4473143188),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step138076 : Forces 14 118 14 [1,3,11,0,9,12,7,0,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step138077 : Forces 14 118 14 [1,3,11,13,9,12,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step138078 : Forces 14 118 14 [1,3,11,0,9,12,7,13,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step138079 : Forces 14 118 14 [1,3,11,0,9,12,7,0,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96341 : Forces 14 118 13 [1,3,11,0,9,12,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138078⟩, True.intro⟩, step138079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96342 : Forces 14 118 13 [1,3,11,0,9,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step96343 : Forces 14 118 13 [1,3,11,0,9,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step55948 : Forces 14 118 12 [1,3,11,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step96339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96340⟩, True.intro⟩, step96341⟩, True.intro⟩, step96342⟩, True.intro⟩, step96343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96344 : Forces 14 118 13 [1,3,0,11,9,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96345 : Forces 14 118 13 [1,3,12,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step138080 : Forces 14 118 14 [1,3,0,11,9,12,7,0,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138081 : Forces 14 118 14 [1,3,13,11,9,12,7,0,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step138082 : Forces 14 118 14 [1,3,0,11,9,12,7,13,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step138083 : Forces 14 118 14 [1,3,0,11,9,12,7,0,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96346 : Forces 14 118 13 [1,3,0,11,9,12,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138082⟩, True.intro⟩, step138083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138084 : Forces 14 118 14 [1,3,0,11,9,0,7,12,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step138085 : Forces 14 118 14 [1,3,13,11,9,0,7,12,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step138086 : Forces 14 118 14 [1,3,0,11,9,13,7,12,5,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step138087 : Forces 14 118 14 [1,3,0,11,9,0,7,12,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96347 : Forces 14 118 13 [1,3,0,11,9,0,7,12,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138085⟩, True.intro⟩, True.intro⟩, step138086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96348 : Forces 14 118 13 [1,3,0,11,9,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step55949 : Forces 14 118 12 [1,3,0,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step96344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96345⟩, True.intro⟩, True.intro⟩, step96346⟩, True.intro⟩, step96347⟩, True.intro⟩, step96348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55950 : Forces 14 118 12 [1,3,0,0,9,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step55951 : Forces 14 118 12 [1,3,0,0,9,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step55952 : Forces 14 118 12 [1,3,0,0,9,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30309 : Forces 14 118 11 [1,3,0,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step55947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55948⟩, step55949⟩, True.intro⟩, step55950⟩, True.intro⟩, step55951⟩, True.intro⟩, step55952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16410 : Forces 14 118 10 [1,3,0,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30304⟩, step30305⟩, True.intro⟩, step30306⟩, True.intro⟩, step30307⟩, True.intro⟩, step30308⟩, step30309⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
