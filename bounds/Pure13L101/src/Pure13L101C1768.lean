import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44213 : Forces 13 101 9 [2,1,0,7,0,0,0,0,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step44214 : Forces 13 101 9 [2,1,8,7,0,0,0,0,6,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44215 : Forces 13 101 9 [2,1,0,7,8,0,0,0,6,0,4,5] [] Required := by
  refine priced 9999 [(833,p 0x3262926534c831439882c518828c2),(278,p 0x32629255344731439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step154734 : Forces 13 101 11 [2,1,0,7,0,8,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154735 : Forces 13 101 11 [2,1,10,7,0,8,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step236569 : Forces 13 101 12 [2,1,0,7,10,8,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step236570 : Forces 13 101 12 [2,1,11,7,10,8,0,0,6,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step332152 : Forces 13 101 13 [2,1,0,7,10,8,11,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332153 : Forces 13 101 13 [2,1,12,7,10,8,11,0,6,0,4,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step332154 : Forces 13 101 13 [2,1,0,7,10,8,11,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step332155 : Forces 13 101 13 [2,1,0,7,10,8,11,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step236571 : Forces 13 101 12 [2,1,0,7,10,8,11,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332154⟩, True.intro⟩, step332155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236572 : Forces 13 101 12 [2,1,0,7,10,8,0,11,6,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step236573 : Forces 13 101 12 [2,1,0,7,10,8,0,0,6,11,4,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step154736 : Forces 13 101 11 [2,1,0,7,10,8,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236571⟩, step236572⟩, True.intro⟩, step236573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236574 : Forces 13 101 12 [2,1,0,7,0,8,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236575 : Forces 13 101 12 [2,1,11,7,0,8,10,0,6,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step236576 : Forces 13 101 12 [2,1,0,7,11,8,10,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step332156 : Forces 13 101 13 [2,1,0,7,0,8,10,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332157 : Forces 13 101 13 [2,1,12,7,0,8,10,11,6,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x325a923462902946)] ?_
  decide +kernel

theorem step332158 : Forces 13 101 13 [2,1,0,7,12,8,10,11,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332159 : Forces 13 101 13 [2,1,0,7,0,8,10,11,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step236577 : Forces 13 101 12 [2,1,0,7,0,8,10,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step332156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332157⟩, True.intro⟩, step332158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236578 : Forces 13 101 12 [2,1,0,7,0,8,10,0,6,11,4,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154737 : Forces 13 101 11 [2,1,0,7,0,8,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236575⟩, True.intro⟩, step236576⟩, True.intro⟩, True.intro⟩, step236577⟩, True.intro⟩, step236578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236579 : Forces 13 101 12 [2,1,0,7,0,8,0,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236580 : Forces 13 101 12 [2,1,11,7,0,8,0,10,6,0,4,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step236581 : Forces 13 101 12 [2,1,0,7,11,8,0,10,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332160 : Forces 13 101 13 [2,1,0,7,0,8,11,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332161 : Forces 13 101 13 [2,1,12,7,0,8,11,10,6,0,4,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step332162 : Forces 13 101 13 [2,1,0,7,12,8,11,10,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332163 : Forces 13 101 13 [2,1,0,7,0,8,11,10,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step236582 : Forces 13 101 12 [2,1,0,7,0,8,11,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step332160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332161⟩, True.intro⟩, step332162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236583 : Forces 13 101 12 [2,1,0,7,0,8,0,10,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154738 : Forces 13 101 11 [2,1,0,7,0,8,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step236579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236580⟩, True.intro⟩, step236581⟩, True.intro⟩, step236582⟩, True.intro⟩, True.intro⟩, step236583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154739 : Forces 13 101 11 [2,1,0,7,0,8,0,0,6,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e394824418820c2),(417,p 0x4d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step91241 : Forces 13 101 10 [2,1,0,7,0,8,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step154734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154735⟩, True.intro⟩, step154736⟩, True.intro⟩, step154737⟩, step154738⟩, True.intro⟩, step154739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44216 : Forces 13 101 9 [2,1,0,7,0,8,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91241
  decide +kernel

theorem step44217 : Forces 13 101 9 [2,1,0,7,0,0,8,0,6,0,4,5] [] Required := by
  refine priced 33 [(1,p 0x32629264a41c9a239482c518828c2),(2,p 0x3262925c941c99e39482c518828c2),(1,p 0x32629254941c89e314824418820c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step44218 : Forces 13 101 9 [2,1,0,7,0,0,0,8,6,0,4,5] [] Required := by
  refine priced 10002 [(641,p 0x3262923148269a239482c518828c2),(128,p 0x32629231482699e31482c518828c2),(257,p 0x3262922d482699e31482c518828c2),(128,p 0x3262922d482699a314824418820c2),(769,p 0x1e318c)] ?_
  decide +kernel

theorem step44219 : Forces 13 101 9 [2,1,0,7,0,0,0,0,6,8,4,5] [] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step19690 : Forces 13 101 8 [2,1,0,7,0,0,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step44213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44214⟩, True.intro⟩, step44215⟩, step44216⟩, step44217⟩, step44218⟩, True.intro⟩, step44219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44220 : Forces 13 101 9 [2,1,0,0,7,0,0,0,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step44221 : Forces 13 101 9 [2,1,8,0,7,0,0,0,6,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44222 : Forces 13 101 9 [2,1,0,8,7,0,0,0,6,0,4,5] [] Required := by
  refine priced 9999 [(833,p 0x3262926534c831439882c518828c2),(278,p 0x32629255344731439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step154740 : Forces 13 101 11 [2,1,0,0,7,8,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step154741 : Forces 13 101 11 [2,1,10,0,7,8,0,0,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step236584 : Forces 13 101 12 [2,1,0,10,7,8,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step236585 : Forces 13 101 12 [2,1,11,10,7,8,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step332164 : Forces 13 101 13 [2,1,0,10,7,8,11,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332165 : Forces 13 101 13 [2,1,12,10,7,8,11,0,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332166 : Forces 13 101 13 [2,1,0,10,7,8,11,12,6,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step395633 : Forces 13 101 14 [2,1,0,10,7,8,11,0,6,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step395634 : Forces 13 101 14 [2,1,13,10,7,8,11,0,6,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step395635 : Forces 13 101 14 [2,1,0,10,7,8,11,13,6,12,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step332167 : Forces 13 101 13 [2,1,0,10,7,8,11,0,6,12,4,5] [] Required := by
  refine splitGap ?_ step395633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236586 : Forces 13 101 12 [2,1,0,10,7,8,11,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332166⟩, True.intro⟩, step332167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236587 : Forces 13 101 12 [2,1,0,10,7,8,0,11,6,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step236588 : Forces 13 101 12 [2,1,0,10,7,8,0,0,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154742 : Forces 13 101 11 [2,1,0,10,7,8,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236586⟩, step236587⟩, True.intro⟩, step236588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236589 : Forces 13 101 12 [2,1,0,0,7,8,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395636 : Forces 13 101 14 [2,1,11,0,7,8,10,0,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395637 : Forces 13 101 14 [2,1,11,13,7,8,10,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step448898 : Forces 13 101 17 [2,1,11,0,7,8,10,13,6,0,4,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448899 : Forces 13 101 17 [2,1,11,16,7,8,10,13,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step448900 : Forces 13 101 17 [2,1,11,0,7,8,10,13,6,16,4,5] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step443165 : Forces 13 101 16 [2,1,11,0,7,8,10,13,6,0,4,5] [] Required := by
  refine splitGap ?_ step448898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428946 : Forces 13 101 15 [2,1,11,0,7,8,10,13,6,0,4,5] [] Required := by
  refine advance 4 6 ?_ step443165
  decide +kernel

theorem step395638 : Forces 13 101 14 [2,1,11,0,7,8,10,13,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428946
  decide +kernel

theorem step395639 : Forces 13 101 14 [2,1,11,0,7,8,10,0,6,13,4,5] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step332168 : Forces 13 101 13 [2,1,11,0,7,8,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step395636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395638⟩, True.intro⟩, step395639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236590 : Forces 13 101 12 [2,1,11,0,7,8,10,0,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step332168
  decide +kernel

theorem step236591 : Forces 13 101 12 [2,1,0,11,7,8,10,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step332169 : Forces 13 101 13 [2,1,0,0,7,8,10,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332170 : Forces 13 101 13 [2,1,12,0,7,8,10,11,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332171 : Forces 13 101 13 [2,1,0,12,7,8,10,11,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332172 : Forces 13 101 13 [2,1,0,0,7,8,10,11,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step236592 : Forces 13 101 12 [2,1,0,0,7,8,10,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step332169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332170⟩, step332171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236593 : Forces 13 101 12 [2,1,0,0,7,8,10,0,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154743 : Forces 13 101 11 [2,1,0,0,7,8,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236590⟩, step236591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236592⟩, True.intro⟩, step236593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236594 : Forces 13 101 12 [2,1,0,0,7,8,0,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236595 : Forces 13 101 12 [2,1,11,0,7,8,0,10,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step236596 : Forces 13 101 12 [2,1,0,11,7,8,0,10,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332173 : Forces 13 101 13 [2,1,0,0,7,8,11,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332174 : Forces 13 101 13 [2,1,12,0,7,8,11,10,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332175 : Forces 13 101 13 [2,1,0,12,7,8,11,10,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332176 : Forces 13 101 13 [2,1,0,0,7,8,11,10,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step236597 : Forces 13 101 12 [2,1,0,0,7,8,11,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step332173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332174⟩, step332175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236598 : Forces 13 101 12 [2,1,0,0,7,8,0,10,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154744 : Forces 13 101 11 [2,1,0,0,7,8,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step236594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236595⟩, step236596⟩, True.intro⟩, True.intro⟩, step236597⟩, True.intro⟩, True.intro⟩, step236598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154745 : Forces 13 101 11 [2,1,0,0,7,8,0,0,6,10,4,5] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91242 : Forces 13 101 10 [2,1,0,0,7,8,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step154740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154741⟩, step154742⟩, True.intro⟩, True.intro⟩, step154743⟩, step154744⟩, True.intro⟩, step154745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44223 : Forces 13 101 9 [2,1,0,0,7,8,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91242
  decide +kernel

theorem step154746 : Forces 13 101 11 [2,1,0,0,7,0,8,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step332177 : Forces 13 101 13 [2,1,10,0,7,0,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step332178 : Forces 13 101 13 [2,1,10,12,7,0,8,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step428947 : Forces 13 101 15 [2,1,10,0,7,12,8,0,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step428948 : Forces 13 101 15 [2,1,10,14,7,12,8,0,6,0,4,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step428949 : Forces 13 101 15 [2,1,10,0,7,12,8,14,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step428950 : Forces 13 101 15 [2,1,10,0,7,12,8,0,6,14,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step395640 : Forces 13 101 14 [2,1,10,0,7,12,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step428947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428949⟩, True.intro⟩, step428950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332179 : Forces 13 101 13 [2,1,10,0,7,12,8,0,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step395640
  decide +kernel

theorem step332180 : Forces 13 101 13 [2,1,10,0,7,0,8,12,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c5245a9044731468a41852082902),(1,p 0xa528318c),(2,p 0x318c)] ?_
  decide +kernel

theorem step332181 : Forces 13 101 13 [2,1,10,0,7,0,8,0,6,12,4,5] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c631458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step236599 : Forces 13 101 12 [2,1,10,0,7,0,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step332178⟩, True.intro⟩, step332179⟩, True.intro⟩, step332180⟩, True.intro⟩, step332181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154747 : Forces 13 101 11 [2,1,10,0,7,0,8,0,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step236599
  decide +kernel

theorem step236600 : Forces 13 101 12 [2,1,0,10,7,0,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236601 : Forces 13 101 12 [2,1,11,10,7,0,8,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step332182 : Forces 13 101 13 [2,1,0,10,7,11,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332183 : Forces 13 101 13 [2,1,12,10,7,11,8,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step332184 : Forces 13 101 13 [2,1,0,10,7,11,8,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step332185 : Forces 13 101 13 [2,1,0,10,7,11,8,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step236602 : Forces 13 101 12 [2,1,0,10,7,11,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332184⟩, True.intro⟩, step332185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236603 : Forces 13 101 12 [2,1,0,10,7,0,8,11,6,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step236604 : Forces 13 101 12 [2,1,0,10,7,0,8,0,6,11,4,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step154748 : Forces 13 101 11 [2,1,0,10,7,0,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236601⟩, True.intro⟩, True.intro⟩, step236602⟩, True.intro⟩, step236603⟩, True.intro⟩, step236604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236605 : Forces 13 101 12 [2,1,0,0,7,10,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395641 : Forces 13 101 14 [2,1,11,0,7,10,8,0,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395642 : Forces 13 101 14 [2,1,11,13,7,10,8,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step443166 : Forces 13 101 16 [2,1,11,0,7,10,8,13,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443167 : Forces 13 101 16 [2,1,11,15,7,10,8,13,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step443168 : Forces 13 101 16 [2,1,11,0,7,10,8,13,6,15,4,5] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step428951 : Forces 13 101 15 [2,1,11,0,7,10,8,13,6,0,4,5] [] Required := by
  refine splitGap ?_ step443166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395643 : Forces 13 101 14 [2,1,11,0,7,10,8,13,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428951
  decide +kernel

theorem step395644 : Forces 13 101 14 [2,1,11,0,7,10,8,0,6,13,4,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step332186 : Forces 13 101 13 [2,1,11,0,7,10,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step395641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395643⟩, True.intro⟩, step395644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236606 : Forces 13 101 12 [2,1,11,0,7,10,8,0,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step332186
  decide +kernel

theorem step236607 : Forces 13 101 12 [2,1,0,11,7,10,8,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step236608 : Forces 13 101 12 [2,1,0,0,7,10,8,11,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step236609 : Forces 13 101 12 [2,1,0,0,7,10,8,0,6,11,4,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154749 : Forces 13 101 11 [2,1,0,0,7,10,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236606⟩, step236607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236608⟩, True.intro⟩, step236609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236610 : Forces 13 101 12 [2,1,0,0,7,0,8,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395645 : Forces 13 101 14 [2,1,11,0,7,0,8,10,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395646 : Forces 13 101 14 [2,1,11,13,7,0,8,10,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step443169 : Forces 13 101 16 [2,1,11,0,7,13,8,10,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443170 : Forces 13 101 16 [2,1,11,15,7,13,8,10,6,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a90)] ?_
  decide +kernel

theorem step443171 : Forces 13 101 16 [2,1,11,0,7,13,8,10,6,15,4,5] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step428952 : Forces 13 101 15 [2,1,11,0,7,13,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step443169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395647 : Forces 13 101 14 [2,1,11,0,7,13,8,10,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428952
  decide +kernel

theorem step395648 : Forces 13 101 14 [2,1,11,0,7,0,8,10,6,13,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step332187 : Forces 13 101 13 [2,1,11,0,7,0,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step395645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395646⟩, True.intro⟩, step395647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236611 : Forces 13 101 12 [2,1,11,0,7,0,8,10,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step332187
  decide +kernel

theorem step236612 : Forces 13 101 12 [2,1,0,11,7,0,8,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step236613 : Forces 13 101 12 [2,1,0,0,7,11,8,10,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step236614 : Forces 13 101 12 [2,1,0,0,7,0,8,10,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154750 : Forces 13 101 11 [2,1,0,0,7,0,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step236610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236611⟩, step236612⟩, True.intro⟩, step236613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154751 : Forces 13 101 11 [2,1,0,0,7,0,8,0,6,10,4,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step91243 : Forces 13 101 10 [2,1,0,0,7,0,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step154746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154747⟩, step154748⟩, True.intro⟩, step154749⟩, True.intro⟩, step154750⟩, True.intro⟩, step154751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44224 : Forces 13 101 9 [2,1,0,0,7,0,8,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91243
  decide +kernel

theorem step44225 : Forces 13 101 9 [2,1,0,0,7,0,0,8,6,0,4,5] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step44226 : Forces 13 101 9 [2,1,0,0,7,0,0,0,6,8,4,5] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19691 : Forces 13 101 8 [2,1,0,0,7,0,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step44220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44221⟩, step44222⟩, True.intro⟩, step44223⟩, step44224⟩, step44225⟩, True.intro⟩, step44226⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
