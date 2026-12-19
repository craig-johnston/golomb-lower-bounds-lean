import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34201 : Forces 14 118 11 [1,7,9,0,3,0,0,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step34202 : Forces 14 118 11 [1,7,9,10,3,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step65314 : Forces 14 118 12 [1,7,9,0,3,10,0,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step65315 : Forces 14 118 12 [1,7,9,11,3,10,0,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step112216 : Forces 14 118 13 [1,7,9,0,3,10,11,0,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step112217 : Forces 14 118 13 [1,7,9,12,3,10,11,0,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step167928 : Forces 14 118 15 [1,7,9,0,3,10,11,12,0,5,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167929 : Forces 14 118 15 [1,7,9,14,3,10,11,12,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step177566 : Forces 14 118 16 [1,7,9,0,3,10,11,12,14,5,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step177567 : Forces 14 118 16 [1,7,9,15,3,10,11,12,14,5,0,4,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step177568 : Forces 14 118 16 [1,7,9,0,3,10,11,12,14,5,15,4,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step167930 : Forces 14 118 15 [1,7,9,0,3,10,11,12,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step177566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167931 : Forces 14 118 15 [1,7,9,0,3,10,11,12,0,5,14,4,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step150024 : Forces 14 118 14 [1,7,9,0,3,10,11,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step167928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167930⟩, True.intro⟩, step167931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112218 : Forces 14 118 13 [1,7,9,0,3,10,11,12,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step150024
  decide +kernel

theorem step112219 : Forces 14 118 13 [1,7,9,0,3,10,11,0,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112220 : Forces 14 118 13 [1,7,9,0,3,10,11,0,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65316 : Forces 14 118 12 [1,7,9,0,3,10,11,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112218⟩, step112219⟩, True.intro⟩, step112220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112221 : Forces 14 118 13 [1,7,9,0,3,10,0,11,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112222 : Forces 14 118 13 [1,7,9,12,3,10,0,11,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step167932 : Forces 14 118 15 [1,7,9,0,3,10,12,11,0,5,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167933 : Forces 14 118 15 [1,7,9,14,3,10,12,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step167934 : Forces 14 118 15 [1,7,9,0,3,10,12,11,14,5,0,4,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step167935 : Forces 14 118 15 [1,7,9,0,3,10,12,11,0,5,14,4,2] [] Required := by
  refine collision 4 7 9 13 25 ?_
  decide +kernel

theorem step150025 : Forces 14 118 14 [1,7,9,0,3,10,12,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step167932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167934⟩, True.intro⟩, step167935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112223 : Forces 14 118 13 [1,7,9,0,3,10,12,11,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step150025
  decide +kernel

theorem step112224 : Forces 14 118 13 [1,7,9,0,3,10,0,11,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112225 : Forces 14 118 13 [1,7,9,0,3,10,0,11,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65317 : Forces 14 118 12 [1,7,9,0,3,10,0,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112222⟩, True.intro⟩, True.intro⟩, step112223⟩, True.intro⟩, step112224⟩, True.intro⟩, step112225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65318 : Forces 14 118 12 [1,7,9,0,3,10,0,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step65319 : Forces 14 118 12 [1,7,9,0,3,10,0,0,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34203 : Forces 14 118 11 [1,7,9,0,3,10,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65315⟩, True.intro⟩, True.intro⟩, step65316⟩, step65317⟩, step65318⟩, True.intro⟩, step65319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65320 : Forces 14 118 12 [1,7,9,0,3,0,10,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step65321 : Forces 14 118 12 [1,7,9,11,3,0,10,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step112226 : Forces 14 118 13 [1,7,9,0,3,11,10,0,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step112227 : Forces 14 118 13 [1,7,9,12,3,11,10,0,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step150026 : Forces 14 118 14 [1,7,9,0,3,11,10,12,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150027 : Forces 14 118 14 [1,7,9,13,3,11,10,12,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step177569 : Forces 14 118 16 [1,7,9,0,3,11,10,12,13,5,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step177570 : Forces 14 118 16 [1,7,9,15,3,11,10,12,13,5,0,4,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step177571 : Forces 14 118 16 [1,7,9,0,3,11,10,12,13,5,15,4,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step167936 : Forces 14 118 15 [1,7,9,0,3,11,10,12,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step177569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150028 : Forces 14 118 14 [1,7,9,0,3,11,10,12,13,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step167936
  decide +kernel

theorem step150029 : Forces 14 118 14 [1,7,9,0,3,11,10,12,0,5,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112228 : Forces 14 118 13 [1,7,9,0,3,11,10,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150028⟩, True.intro⟩, step150029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112229 : Forces 14 118 13 [1,7,9,0,3,11,10,0,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112230 : Forces 14 118 13 [1,7,9,0,3,11,10,0,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65322 : Forces 14 118 12 [1,7,9,0,3,11,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112228⟩, step112229⟩, True.intro⟩, step112230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112231 : Forces 14 118 13 [1,7,9,0,3,0,10,11,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112232 : Forces 14 118 13 [1,7,9,12,3,0,10,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step150030 : Forces 14 118 14 [1,7,9,0,3,12,10,11,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150031 : Forces 14 118 14 [1,7,9,13,3,12,10,11,0,5,0,4,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step167937 : Forces 14 118 15 [1,7,9,0,3,12,10,11,13,5,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167938 : Forces 14 118 15 [1,7,9,14,3,12,10,11,13,5,0,4,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step167939 : Forces 14 118 15 [1,7,9,0,3,12,10,11,13,5,14,4,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step150032 : Forces 14 118 14 [1,7,9,0,3,12,10,11,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step167937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150033 : Forces 14 118 14 [1,7,9,0,3,12,10,11,0,5,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112233 : Forces 14 118 13 [1,7,9,0,3,12,10,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150032⟩, True.intro⟩, step150033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112234 : Forces 14 118 13 [1,7,9,0,3,0,10,11,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112235 : Forces 14 118 13 [1,7,9,0,3,0,10,11,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65323 : Forces 14 118 12 [1,7,9,0,3,0,10,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112232⟩, True.intro⟩, step112233⟩, True.intro⟩, True.intro⟩, step112234⟩, True.intro⟩, step112235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65324 : Forces 14 118 12 [1,7,9,0,3,0,10,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step65325 : Forces 14 118 12 [1,7,9,0,3,0,10,0,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34204 : Forces 14 118 11 [1,7,9,0,3,0,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65321⟩, True.intro⟩, step65322⟩, True.intro⟩, step65323⟩, step65324⟩, True.intro⟩, step65325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65326 : Forces 14 118 12 [1,7,9,0,3,0,0,10,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65327 : Forces 14 118 12 [1,7,9,11,3,0,0,10,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step112236 : Forces 14 118 13 [1,7,9,0,3,11,0,10,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112237 : Forces 14 118 13 [1,7,9,12,3,11,0,10,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step150034 : Forces 14 118 14 [1,7,9,0,3,11,12,10,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150035 : Forces 14 118 14 [1,7,9,13,3,11,12,10,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step150036 : Forces 14 118 14 [1,7,9,0,3,11,12,10,13,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step150037 : Forces 14 118 14 [1,7,9,0,3,11,12,10,0,5,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112238 : Forces 14 118 13 [1,7,9,0,3,11,12,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150036⟩, True.intro⟩, step150037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112239 : Forces 14 118 13 [1,7,9,0,3,11,0,10,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112240 : Forces 14 118 13 [1,7,9,0,3,11,0,10,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65328 : Forces 14 118 12 [1,7,9,0,3,11,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112237⟩, True.intro⟩, True.intro⟩, step112238⟩, True.intro⟩, step112239⟩, True.intro⟩, step112240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112241 : Forces 14 118 13 [1,7,9,0,3,0,11,10,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112242 : Forces 14 118 13 [1,7,9,12,3,0,11,10,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step150038 : Forces 14 118 14 [1,7,9,0,3,12,11,10,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150039 : Forces 14 118 14 [1,7,9,13,3,12,11,10,0,5,0,4,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step150040 : Forces 14 118 14 [1,7,9,0,3,12,11,10,13,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step150041 : Forces 14 118 14 [1,7,9,0,3,12,11,10,0,5,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112243 : Forces 14 118 13 [1,7,9,0,3,12,11,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150040⟩, True.intro⟩, step150041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112244 : Forces 14 118 13 [1,7,9,0,3,0,11,10,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112245 : Forces 14 118 13 [1,7,9,0,3,0,11,10,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65329 : Forces 14 118 12 [1,7,9,0,3,0,11,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112242⟩, True.intro⟩, step112243⟩, True.intro⟩, True.intro⟩, step112244⟩, True.intro⟩, step112245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65330 : Forces 14 118 12 [1,7,9,0,3,0,0,10,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step65331 : Forces 14 118 12 [1,7,9,0,3,0,0,10,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34205 : Forces 14 118 11 [1,7,9,0,3,0,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65327⟩, True.intro⟩, step65328⟩, step65329⟩, True.intro⟩, step65330⟩, True.intro⟩, step65331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34206 : Forces 14 118 11 [1,7,9,0,3,0,0,0,10,5,0,4,2] [] Required := by
  refine priced 9998 [(238,p 0x6cd5a86ad25d54c931478c41852082902),(476,p 0x6cd5a86ad25d54c831478c41852082902),(238,p 0x6cd5a86ad25d544831468a41852082902),(477,p 0x2d6b2279a318a)] ?_
  decide +kernel

theorem step34207 : Forces 14 118 11 [1,7,9,0,3,0,0,0,0,5,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step18175 : Forces 14 118 10 [1,7,9,0,3,0,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34202⟩, True.intro⟩, step34203⟩, step34204⟩, step34205⟩, step34206⟩, True.intro⟩, step34207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18176 : Forces 14 118 10 [1,7,0,9,3,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab51b5d54c8314418834518828c2),(527,p 0xd9ab51b55344831439882c518828c2)] ?_
  decide +kernel

theorem step34208 : Forces 14 118 11 [1,7,0,0,3,9,0,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step65332 : Forces 14 118 12 [1,7,10,0,3,9,0,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step65333 : Forces 14 118 12 [1,7,10,11,3,9,0,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step65334 : Forces 14 118 12 [1,7,10,0,3,9,11,0,0,5,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x366ad46d5290710830841478c41852082902),(417,p 0xd9ab5154c841c2908),(1250,p 0x264210),(833,p 0x4210)] ?_
  decide +kernel

theorem step150042 : Forces 14 118 14 [1,7,10,0,3,9,0,11,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step150043 : Forces 14 118 14 [1,7,10,13,3,9,0,11,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step167940 : Forces 14 118 15 [1,7,10,0,3,9,13,11,0,5,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167941 : Forces 14 118 15 [1,7,10,14,3,9,13,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step167942 : Forces 14 118 15 [1,7,10,0,3,9,13,11,14,5,0,4,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step167943 : Forces 14 118 15 [1,7,10,0,3,9,13,11,0,5,14,4,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step150044 : Forces 14 118 14 [1,7,10,0,3,9,13,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step167940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167942⟩, True.intro⟩, step167943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150045 : Forces 14 118 14 [1,7,10,0,3,9,0,11,13,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150046 : Forces 14 118 14 [1,7,10,0,3,9,0,11,0,5,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step112246 : Forces 14 118 13 [1,7,10,0,3,9,0,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150043⟩, True.intro⟩, True.intro⟩, step150044⟩, True.intro⟩, step150045⟩, True.intro⟩, step150046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65335 : Forces 14 118 12 [1,7,10,0,3,9,0,11,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step112246
  decide +kernel

theorem step65336 : Forces 14 118 12 [1,7,10,0,3,9,0,0,11,5,0,4,2] [] Required := by
  refine priced 10002 [(167,p 0x366ad4356936a94730939478c41852082902),(722,p 0x366ad435692ea92730839478c41852082902),(111,p 0x366ad42d692a88e73073942908)] ?_
  decide +kernel

theorem step65337 : Forces 14 118 12 [1,7,10,0,3,9,0,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34209 : Forces 14 118 11 [1,7,10,0,3,9,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65333⟩, True.intro⟩, True.intro⟩, step65334⟩, step65335⟩, step65336⟩, True.intro⟩, step65337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34210 : Forces 14 118 11 [1,7,0,10,3,9,0,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(889,p 0x6cd5a8daea92730839439c834518828c2),(111,p 0x6cd5a8aa2890730739439c834518828c2)] ?_
  decide +kernel

theorem step34211 : Forces 14 118 11 [1,7,0,0,3,9,10,0,0,5,0,4,2] [] Required := by
  refine priced 10003 [(215,p 0x6cd5a8db6520e29061482913c618830c2),(430,p 0x6cd5a8daa520e250610828f34518828c2),(108,p 0x6cd5a8daa520e210610828f34518828c2),(430,p 0x1b356a2a990838b1c318818c2),(537,p 0x842018c6)] ?_
  decide +kernel

theorem step65338 : Forces 14 118 12 [1,7,0,0,3,9,0,10,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step150047 : Forces 14 118 14 [1,7,11,0,3,9,0,10,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step150048 : Forces 14 118 14 [1,7,11,13,3,9,0,10,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step167944 : Forces 14 118 15 [1,7,11,0,3,9,13,10,0,5,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167945 : Forces 14 118 15 [1,7,11,14,3,9,13,10,0,5,0,4,2] [] Required := by
  refine collision 1 4 5 8 32 ?_
  decide +kernel

theorem step167946 : Forces 14 118 15 [1,7,11,0,3,9,13,10,14,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step167947 : Forces 14 118 15 [1,7,11,0,3,9,13,10,0,5,14,4,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step150049 : Forces 14 118 14 [1,7,11,0,3,9,13,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step167944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167946⟩, True.intro⟩, step167947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150050 : Forces 14 118 14 [1,7,11,0,3,9,0,10,13,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step150051 : Forces 14 118 14 [1,7,11,0,3,9,0,10,0,5,13,4,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step112247 : Forces 14 118 13 [1,7,11,0,3,9,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150048⟩, True.intro⟩, True.intro⟩, step150049⟩, True.intro⟩, step150050⟩, True.intro⟩, step150051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65339 : Forces 14 118 12 [1,7,11,0,3,9,0,10,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step112247
  decide +kernel

theorem step65340 : Forces 14 118 12 [1,7,0,11,3,9,0,10,0,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step65341 : Forces 14 118 12 [1,7,0,0,3,9,11,10,0,5,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cd4a05a4e29261492913c618830c2),(2,p 0x6cd5a8a94940d2c318818c2)] ?_
  decide +kernel

theorem step65342 : Forces 14 118 12 [1,7,0,0,3,9,0,10,11,5,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab41728e614728f34518828c2),(465,p 0x366ad4356916b41524e610728f34518828c2),(232,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step65343 : Forces 14 118 12 [1,7,0,0,3,9,0,10,0,5,11,4,2] [] Required := by
  refine priced 10000 [(351,p 0xd9a941524e612728f34618830c2),(526,p 0xb94941120e610728d2c418820c2),(263,p 0xa94941120e610728d24318818c2),(351,p 0xa9494111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step34212 : Forces 14 118 11 [1,7,0,0,3,9,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65339⟩, step65340⟩, True.intro⟩, True.intro⟩, step65341⟩, True.intro⟩, step65342⟩, True.intro⟩, step65343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34213 : Forces 14 118 11 [1,7,0,0,3,9,0,0,10,5,0,4,2] [] Required := by
  refine priced 10002 [(439,p 0x6cd5a86ad265528e612728f34618830c2),(263,p 0x6cd5a86ad25d524e612728f34618830c2),(131,p 0x6cd5a85ad24d11ce60e728b1c318818c2),(307,p 0x3662d44d11ce60e728b1c318818c2),(88,p 0x2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step34214 : Forces 14 118 11 [1,7,0,0,3,9,0,0,0,5,10,4,2] [] Required := by
  refine priced 10001 [(811,p 0x1b5d524e610728f34518828c2),(270,p 0x154d11ce60e728d1c318818c2),(270,p 0x9a288e73091c318818c2)] ?_
  decide +kernel

theorem step18177 : Forces 14 118 10 [1,7,0,0,3,9,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34209⟩, step34210⟩, True.intro⟩, True.intro⟩, step34211⟩, step34212⟩, step34213⟩, True.intro⟩, step34214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34215 : Forces 14 118 11 [1,7,0,0,3,0,9,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step65344 : Forces 14 118 12 [1,7,10,0,3,0,9,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step65345 : Forces 14 118 12 [1,7,10,11,3,0,9,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step112248 : Forces 14 118 13 [1,7,10,0,3,11,9,0,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step112249 : Forces 14 118 13 [1,7,10,12,3,11,9,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step150052 : Forces 14 118 14 [1,7,10,0,3,11,9,12,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150053 : Forces 14 118 14 [1,7,10,13,3,11,9,12,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step150054 : Forces 14 118 14 [1,7,10,0,3,11,9,12,13,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150055 : Forces 14 118 14 [1,7,10,0,3,11,9,12,0,5,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step112250 : Forces 14 118 13 [1,7,10,0,3,11,9,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150054⟩, True.intro⟩, step150055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112251 : Forces 14 118 13 [1,7,10,0,3,11,9,0,12,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step112252 : Forces 14 118 13 [1,7,10,0,3,11,9,0,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65346 : Forces 14 118 12 [1,7,10,0,3,11,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112250⟩, step112251⟩, True.intro⟩, step112252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112253 : Forces 14 118 13 [1,7,10,0,3,0,9,11,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112254 : Forces 14 118 13 [1,7,10,12,3,0,9,11,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step150056 : Forces 14 118 14 [1,7,10,0,3,12,9,11,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150057 : Forces 14 118 14 [1,7,10,13,3,12,9,11,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step150058 : Forces 14 118 14 [1,7,10,0,3,12,9,11,13,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150059 : Forces 14 118 14 [1,7,10,0,3,12,9,11,0,5,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step112255 : Forces 14 118 13 [1,7,10,0,3,12,9,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150058⟩, True.intro⟩, step150059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112256 : Forces 14 118 13 [1,7,10,0,3,0,9,11,12,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step112257 : Forces 14 118 13 [1,7,10,0,3,0,9,11,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65347 : Forces 14 118 12 [1,7,10,0,3,0,9,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112254⟩, True.intro⟩, step112255⟩, True.intro⟩, True.intro⟩, step112256⟩, True.intro⟩, step112257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65348 : Forces 14 118 12 [1,7,10,0,3,0,9,0,11,5,0,4,2] [] Required := by
  refine priced 10000 [(303,p 0x366ad435692e520e4c931478c41852082902),(152,p 0x366ad435692e520e4c831478c41852082902),(151,p 0x366ad435692e520e4c831478a41852082902),(152,p 0x366ad435692a520e4c831478a41852082902),(151,p 0x366ad435692a520e4c831468a41852082902),(303,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step65349 : Forces 14 118 12 [1,7,10,0,3,0,9,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34216 : Forces 14 118 11 [1,7,10,0,3,0,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65345⟩, True.intro⟩, step65346⟩, True.intro⟩, step65347⟩, step65348⟩, True.intro⟩, step65349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34217 : Forces 14 118 11 [1,7,0,10,3,0,9,0,0,5,0,4,2] [] Required := by
  refine priced 10003 [(256,p 0x6cd5a8dae520e4c8314418834518828c2),(513,p 0x6cd5a8dae520e4c8314398834518828c2),(257,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step34218 : Forces 14 118 11 [1,7,0,0,3,10,9,0,0,5,0,4,2] [] Required := by
  refine priced 10003 [(215,p 0x6cd5a8db6520e29061482913c618830c2),(430,p 0x6cd5a8daa520e250610828f34518828c2),(108,p 0x6cd5a8daa520e210610828f34518828c2),(430,p 0x1b356a2a990838b1c318818c2),(537,p 0x842018c6)] ?_
  decide +kernel

theorem step65350 : Forces 14 118 12 [1,7,0,0,3,0,9,10,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step65351 : Forces 14 118 12 [1,7,11,0,3,0,9,10,0,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step65352 : Forces 14 118 12 [1,7,0,11,3,0,9,10,0,5,0,4,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step112258 : Forces 14 118 13 [1,7,0,0,3,11,9,10,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step112259 : Forces 14 118 13 [1,7,12,0,3,11,9,10,0,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step112260 : Forces 14 118 13 [1,7,0,12,3,11,9,10,0,5,0,4,2] [] Required := by
  refine priced 10001 [(9,p 0xd9ab51b352816938a498524a34618830c2),(32,p 0xd9ab51b312816938a498524a34618830c2),(21,p 0xd9ab51b312816938a498524a34618828c2),(9,p 0x6cd5a8d98940a49c524c34618828c2),(22,p 0x6cd5a8d96940a49c524c34618828c2),(9,p 0x6cd5a8d96940a49c4a4c34618828c2),(459,p 0x6cd5a8d96940a49c4a4c34518828c2),(31,p 0x6cd5a8d94940a49c4a4c34518828c2),(70,p 0x366ad45ca4a0524e2c518828c2),(237,p 0x366ad454a4a04a4e24418820c2),(343,p 0x1b356a2a525024418818c2),(57,p 0x52521c318818c2)] ?_
  decide +kernel

theorem step112261 : Forces 14 118 13 [1,7,0,0,3,11,9,10,12,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step112262 : Forces 14 118 13 [1,7,0,0,3,11,9,10,0,5,12,4,2] [] Required := by
  refine collision 4 7 9 13 23 ?_
  decide +kernel

theorem step65353 : Forces 14 118 12 [1,7,0,0,3,11,9,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112259⟩, step112260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112261⟩, True.intro⟩, step112262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65354 : Forces 14 118 12 [1,7,0,0,3,0,9,10,11,5,0,4,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step65355 : Forces 14 118 12 [1,7,0,0,3,0,9,10,0,5,11,4,2] [] Required := by
  refine priced 10003 [(536,p 0xd96940a49c890628f2c518828c2),(178,p 0xb94940a49c890628d2c518828c2),(179,p 0xa94940949c890628d2c318818c2),(357,p 0xa94940949c890628b2c318818c2),(179,p 0xa92940949c890628b2c318818c2)] ?_
  decide +kernel

theorem step34219 : Forces 14 118 11 [1,7,0,0,3,0,9,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65351⟩, step65352⟩, True.intro⟩, step65353⟩, True.intro⟩, True.intro⟩, step65354⟩, True.intro⟩, step65355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34220 : Forces 14 118 11 [1,7,0,0,3,0,9,0,10,5,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x6cd5a86ad25ca41c992628f34518828c2),(1,p 0x6cd5a86ad254a41c890628d2c518828c2),(1,p 0x365ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step34221 : Forces 14 118 11 [1,7,0,0,3,0,9,0,0,5,10,4,2] [] Required := by
  refine priced 10000 [(625,p 0x1b5ca41c890628f2c518828c2),(208,p 0x1754941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18178 : Forces 14 118 10 [1,7,0,0,3,0,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34216⟩, step34217⟩, True.intro⟩, step34218⟩, True.intro⟩, step34219⟩, step34220⟩, True.intro⟩, step34221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34222 : Forces 14 118 11 [1,7,0,0,3,0,0,9,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step65356 : Forces 14 118 12 [1,7,10,0,3,0,0,9,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65357 : Forces 14 118 12 [1,7,10,11,3,0,0,9,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step112263 : Forces 14 118 13 [1,7,10,0,3,11,0,9,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112264 : Forces 14 118 13 [1,7,10,12,3,11,0,9,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step150060 : Forces 14 118 14 [1,7,10,0,3,11,12,9,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150061 : Forces 14 118 14 [1,7,10,13,3,11,12,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step150062 : Forces 14 118 14 [1,7,10,0,3,11,12,9,13,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150063 : Forces 14 118 14 [1,7,10,0,3,11,12,9,0,5,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step112265 : Forces 14 118 13 [1,7,10,0,3,11,12,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150062⟩, True.intro⟩, step150063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112266 : Forces 14 118 13 [1,7,10,0,3,11,0,9,12,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step112267 : Forces 14 118 13 [1,7,10,0,3,11,0,9,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65358 : Forces 14 118 12 [1,7,10,0,3,11,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112264⟩, True.intro⟩, True.intro⟩, step112265⟩, True.intro⟩, step112266⟩, True.intro⟩, step112267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112268 : Forces 14 118 13 [1,7,10,0,3,0,11,9,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112269 : Forces 14 118 13 [1,7,10,12,3,0,11,9,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step150064 : Forces 14 118 14 [1,7,10,0,3,12,11,9,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150065 : Forces 14 118 14 [1,7,10,13,3,12,11,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step150066 : Forces 14 118 14 [1,7,10,0,3,12,11,9,13,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150067 : Forces 14 118 14 [1,7,10,0,3,12,11,9,0,5,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step112270 : Forces 14 118 13 [1,7,10,0,3,12,11,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150066⟩, True.intro⟩, step150067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112271 : Forces 14 118 13 [1,7,10,0,3,0,11,9,12,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step112272 : Forces 14 118 13 [1,7,10,0,3,0,11,9,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65359 : Forces 14 118 12 [1,7,10,0,3,0,11,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112269⟩, True.intro⟩, step112270⟩, True.intro⟩, True.intro⟩, step112271⟩, True.intro⟩, step112272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65360 : Forces 14 118 12 [1,7,10,0,3,0,0,9,11,5,0,4,2] [] Required := by
  refine priced 9999 [(227,p 0x366ad435691ab41754a31478c41862083102),(228,p 0x366ad4356918b4154c931478c41852082902),(227,p 0x366ad4356916b4154c831478c41852082902),(227,p 0x366ad4356916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step65361 : Forces 14 118 12 [1,7,10,0,3,0,0,9,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34223 : Forces 14 118 11 [1,7,10,0,3,0,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65357⟩, True.intro⟩, step65358⟩, step65359⟩, True.intro⟩, step65360⟩, True.intro⟩, step65361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34224 : Forces 14 118 11 [1,7,0,10,3,0,0,9,0,5,0,4,2] [] Required := by
  refine priced 82 [(1,p 0x6cd5a8d9694154c8314418834618830c2),(6,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a949413448314398834518828c2)] ?_
  decide +kernel

theorem step65362 : Forces 14 118 12 [1,7,0,0,3,10,0,9,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step112273 : Forces 14 118 13 [1,7,11,0,3,10,0,9,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112274 : Forces 14 118 13 [1,7,11,12,3,10,0,9,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step167948 : Forces 14 118 15 [1,7,11,0,3,10,12,9,0,5,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167949 : Forces 14 118 15 [1,7,11,14,3,10,12,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step167950 : Forces 14 118 15 [1,7,11,0,3,10,12,9,14,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step167951 : Forces 14 118 15 [1,7,11,0,3,10,12,9,0,5,14,4,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step150068 : Forces 14 118 14 [1,7,11,0,3,10,12,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step167948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167950⟩, True.intro⟩, step167951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112275 : Forces 14 118 13 [1,7,11,0,3,10,12,9,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step150068
  decide +kernel

theorem step112276 : Forces 14 118 13 [1,7,11,0,3,10,0,9,12,5,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(2,p 0x1b356a1ab48d5a0a92730939478c41862083102),(3,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step112277 : Forces 14 118 13 [1,7,11,0,3,10,0,9,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step65363 : Forces 14 118 12 [1,7,11,0,3,10,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112274⟩, True.intro⟩, True.intro⟩, step112275⟩, True.intro⟩, step112276⟩, True.intro⟩, step112277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65364 : Forces 14 118 12 [1,7,0,11,3,10,0,9,0,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step65365 : Forces 14 118 12 [1,7,0,0,3,10,11,9,0,5,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cd4a05a4e29261492913c618830c2),(2,p 0x6cd5a8a94940d2c318818c2)] ?_
  decide +kernel

theorem step65366 : Forces 14 118 12 [1,7,0,0,3,10,0,9,11,5,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab41728e614728f34518828c2),(465,p 0x366ad4356916b41524e610728f34518828c2),(232,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step65367 : Forces 14 118 12 [1,7,0,0,3,10,0,9,0,5,11,4,2] [] Required := by
  refine priced 10000 [(351,p 0xd9a941524e612728f34618830c2),(526,p 0xb94941120e610728d2c418820c2),(263,p 0xa94941120e610728d24318818c2),(351,p 0xa9494111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step34225 : Forces 14 118 11 [1,7,0,0,3,10,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65363⟩, step65364⟩, True.intro⟩, True.intro⟩, step65365⟩, True.intro⟩, step65366⟩, True.intro⟩, step65367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65368 : Forces 14 118 12 [1,7,0,0,3,0,10,9,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step65369 : Forces 14 118 12 [1,7,11,0,3,0,10,9,0,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step65370 : Forces 14 118 12 [1,7,0,11,3,0,10,9,0,5,0,4,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step65371 : Forces 14 118 12 [1,7,0,0,3,11,10,9,0,5,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cd4a05a4e29261492913c618830c2),(2,p 0x6cd5a8a94940d2c318818c2)] ?_
  decide +kernel

theorem step65372 : Forces 14 118 12 [1,7,0,0,3,0,10,9,11,5,0,4,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step65373 : Forces 14 118 12 [1,7,0,0,3,0,10,9,0,5,11,4,2] [] Required := by
  refine priced 10003 [(536,p 0xd96940a49c890628f2c518828c2),(178,p 0xb94940a49c890628d2c518828c2),(179,p 0xa94940949c890628d2c318818c2),(357,p 0xa94940949c890628b2c318818c2),(179,p 0xa92940949c890628b2c318818c2)] ?_
  decide +kernel

theorem step34226 : Forces 14 118 11 [1,7,0,0,3,0,10,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step65368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65369⟩, step65370⟩, True.intro⟩, step65371⟩, True.intro⟩, True.intro⟩, step65372⟩, True.intro⟩, step65373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34227 : Forces 14 118 11 [1,7,0,0,3,0,0,9,10,5,0,4,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step34228 : Forces 14 118 11 [1,7,0,0,3,0,0,9,0,5,10,4,2] [] Required := by
  refine priced 9998 [(496,p 0x1b31282a890629134518828c2),(142,p 0x17292826890628f2c518828c2),(71,p 0x15292822890628d2c318818c2),(1135,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step18179 : Forces 14 118 10 [1,7,0,0,3,0,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34223⟩, step34224⟩, True.intro⟩, step34225⟩, step34226⟩, True.intro⟩, step34227⟩, True.intro⟩, step34228⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
