import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35573 : Forces 14 118 11 [1,4,0,7,9,0,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step35574 : Forces 14 118 11 [1,4,10,7,9,0,0,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step35575 : Forces 14 118 11 [1,4,0,7,9,10,0,3,0,0,0,6,2] [] Required := by
  refine priced 9998 [(278,p 0x6db6cd4a0a92730939441c834618830c2),(139,p 0x6db6cd4a0a92730839441c834618830c2),(277,p 0x6db64b4a0a92730839441c834518828c2),(139,p 0x6db5ca4a0990730839439c82c518828c2),(139,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step67563 : Forces 14 118 12 [1,4,0,7,9,0,10,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step67564 : Forces 14 118 12 [1,4,11,7,9,0,10,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step67565 : Forces 14 118 12 [1,4,0,7,9,11,10,3,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xdb6b94940a49c4a4c2c518828c2),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step67566 : Forces 14 118 12 [1,4,0,7,9,0,10,3,11,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x36d96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step67567 : Forces 14 118 12 [1,4,0,7,9,0,10,3,0,11,0,6,2] [] Required := by
  refine priced 10001 [(654,p 0x366ad46cb4a0524e4c831441882c518828c2),(65,p 0x366ad45ca4a0524e44831439882c518828c2),(327,p 0x366ad454a4a0524e44831439882c518828c2),(65,p 0x1b356a2a5250292722398a2c518828c2)] ?_
  decide +kernel

theorem step114032 : Forces 14 118 13 [1,4,0,7,9,0,10,3,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114033 : Forces 14 118 13 [1,4,12,7,9,0,10,3,0,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step114034 : Forces 14 118 13 [1,4,0,7,9,12,10,3,0,0,11,6,2] [] Required := by
  refine priced 10003 [(351,p 0x36c96940a49c4a4c2c518828c2),(526,p 0x36b96940a49c4a4c2c518828c2),(176,p 0x1b5cb4a0524e2c518828c2),(175,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step168437 : Forces 14 118 15 [1,4,0,7,9,0,10,3,12,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168438 : Forces 14 118 15 [1,4,14,7,9,0,10,3,12,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168439 : Forces 14 118 15 [1,4,0,7,9,14,10,3,12,0,11,6,2] [] Required := by
  refine priced 10001 [(893,p 0xd9aa48b520528e34518828c2),(178,p 0x529424418820c2)] ?_
  decide +kernel

theorem step168440 : Forces 14 118 15 [1,4,0,7,9,0,10,3,12,14,11,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step150853 : Forces 14 118 14 [1,4,0,7,9,0,10,3,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step168437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168438⟩, True.intro⟩, True.intro⟩, step168439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114035 : Forces 14 118 13 [1,4,0,7,9,0,10,3,12,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step150853
  decide +kernel

theorem step114036 : Forces 14 118 13 [1,4,0,7,9,0,10,3,0,12,11,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6cb4a0524e4c831441882c518828c2),(277,p 0x64a4a0524e44831439882c518828c2),(278,p 0x5ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step67568 : Forces 14 118 12 [1,4,0,7,9,0,10,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step114032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114033⟩, True.intro⟩, True.intro⟩, step114034⟩, True.intro⟩, True.intro⟩, step114035⟩, step114036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35576 : Forces 14 118 11 [1,4,0,7,9,0,10,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67564⟩, True.intro⟩, True.intro⟩, step67565⟩, True.intro⟩, True.intro⟩, step67566⟩, step67567⟩, step67568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67569 : Forces 14 118 12 [1,4,0,7,9,0,0,3,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step67570 : Forces 14 118 12 [1,4,11,7,9,0,0,3,10,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step67571 : Forces 14 118 12 [1,4,0,7,9,11,0,3,10,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step114037 : Forces 14 118 13 [1,4,0,7,9,0,11,3,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step114038 : Forces 14 118 13 [1,4,12,7,9,0,11,3,10,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step114039 : Forces 14 118 13 [1,4,0,7,9,12,11,3,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step114040 : Forces 14 118 13 [1,4,0,7,9,0,11,3,10,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step177769 : Forces 14 118 16 [1,4,0,7,9,0,11,3,10,0,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step177770 : Forces 14 118 16 [1,4,15,7,9,0,11,3,10,0,12,6,2] [] Required := by
  refine collision 0 3 10 13 20 ?_
  decide +kernel

theorem step177771 : Forces 14 118 16 [1,4,0,7,9,15,11,3,10,0,12,6,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step177772 : Forces 14 118 16 [1,4,0,7,9,0,11,3,10,15,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step168441 : Forces 14 118 15 [1,4,0,7,9,0,11,3,10,0,12,6,2] [] Required := by
  refine splitGap ?_ step177769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177770⟩, True.intro⟩, True.intro⟩, step177771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150854 : Forces 14 118 14 [1,4,0,7,9,0,11,3,10,0,12,6,2] [] Required := by
  refine advance 6 8 ?_ step168441
  decide +kernel

theorem step114041 : Forces 14 118 13 [1,4,0,7,9,0,11,3,10,0,12,6,2] [] Required := by
  refine advance 7 9 ?_ step150854
  decide +kernel

theorem step67572 : Forces 14 118 12 [1,4,0,7,9,0,11,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step114037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114038⟩, True.intro⟩, True.intro⟩, step114039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114040⟩, step114041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67573 : Forces 14 118 12 [1,4,0,7,9,0,0,3,10,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step67574 : Forces 14 118 12 [1,4,0,7,9,0,0,3,10,0,11,6,2] [] Required := by
  refine priced 9999 [(357,p 0x1b35491aa4154c9314418834618830c2),(357,p 0x1b35491aa4154c9314418834518828c2),(715,p 0x294a22318c1c318818c2)] ?_
  decide +kernel

theorem step35577 : Forces 14 118 11 [1,4,0,7,9,0,0,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step67569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67570⟩, True.intro⟩, True.intro⟩, step67571⟩, step67572⟩, True.intro⟩, True.intro⟩, step67573⟩, step67574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35578 : Forces 14 118 11 [1,4,0,7,9,0,0,3,0,10,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9a94154c8314418834518828c2),(527,p 0x6cd5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step35579 : Forces 14 118 11 [1,4,0,7,9,0,0,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step18888 : Forces 14 118 10 [1,4,0,7,9,0,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35574⟩, True.intro⟩, True.intro⟩, step35575⟩, step35576⟩, True.intro⟩, step35577⟩, step35578⟩, step35579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35580 : Forces 14 118 11 [1,4,0,7,0,9,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step35581 : Forces 14 118 11 [1,4,10,7,0,9,0,3,0,0,0,6,2] [] Required := by
  refine priced 9999 [(270,p 0x6db6cd4a0a94731320a40c51862883142),(406,p 0xdb6a94941320e61a3148),(135,p 0xdb2a94941320e61a3148),(405,p 0xdb2a94941120e61a3148),(541,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step35582 : Forces 14 118 11 [1,4,0,7,10,9,0,3,0,0,0,6,2] [] Required := by
  refine priced 9998 [(278,p 0x6db6cd4a0a92730939441c834618830c2),(139,p 0x6db6cd4a0a92730839441c834618830c2),(277,p 0x6db64b4a0a92730839441c834518828c2),(139,p 0x6db5ca4a0990730839439c82c518828c2),(139,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step35583 : Forces 14 118 11 [1,4,0,7,0,9,10,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step67575 : Forces 14 118 12 [1,4,0,7,0,9,0,3,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step67576 : Forces 14 118 12 [1,4,11,7,0,9,0,3,10,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x6d7294914a41320e61a3148),(1428,p 0x1b54a524529020e71a2948)] ?_
  decide +kernel

theorem step67577 : Forces 14 118 12 [1,4,0,7,11,9,0,3,10,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step67578 : Forces 14 118 12 [1,4,0,7,0,9,11,3,10,0,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0x36d9aa48d5205a8e294626494834618830c2),(371,p 0xdb6529229481e314824418820c2),(555,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step67579 : Forces 14 118 12 [1,4,0,7,0,9,0,3,10,11,0,6,2] [] Required := by
  refine priced 10002 [(38,p 0x366ad435691ab41728e622414834618830c2),(537,p 0x366ad435691ab41528e622414834618830c2),(38,p 0x366ad435691ab41528e62241482c518828c2),(153,p 0x366ad4316916b41524e61a314824418820c2),(307,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step114042 : Forces 14 118 13 [1,4,0,7,0,9,0,3,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114043 : Forces 14 118 13 [1,4,12,7,0,9,0,3,10,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step114044 : Forces 14 118 13 [1,4,0,7,12,9,0,3,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step168442 : Forces 14 118 15 [1,4,0,7,0,9,12,3,10,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168443 : Forces 14 118 15 [1,4,14,7,0,9,12,3,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168444 : Forces 14 118 15 [1,4,0,7,14,9,12,3,10,0,11,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step168445 : Forces 14 118 15 [1,4,0,7,0,9,12,3,10,14,11,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step150855 : Forces 14 118 14 [1,4,0,7,0,9,12,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step168442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168443⟩, True.intro⟩, step168444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114045 : Forces 14 118 13 [1,4,0,7,0,9,12,3,10,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step150855
  decide +kernel

theorem step114046 : Forces 14 118 13 [1,4,0,7,0,9,0,3,10,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67580 : Forces 14 118 12 [1,4,0,7,0,9,0,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step114042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114043⟩, True.intro⟩, step114044⟩, True.intro⟩, step114045⟩, True.intro⟩, True.intro⟩, step114046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35584 : Forces 14 118 11 [1,4,0,7,0,9,0,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step67575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67576⟩, True.intro⟩, step67577⟩, True.intro⟩, step67578⟩, True.intro⟩, True.intro⟩, step67579⟩, step67580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35585 : Forces 14 118 11 [1,4,0,7,0,9,0,3,0,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step67581 : Forces 14 118 12 [1,4,0,7,0,9,0,3,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67582 : Forces 14 118 12 [1,4,11,7,0,9,0,3,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step67583 : Forces 14 118 12 [1,4,0,7,11,9,0,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step114047 : Forces 14 118 13 [1,4,0,7,0,9,11,3,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step114048 : Forces 14 118 13 [1,4,12,7,0,9,11,3,0,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step150856 : Forces 14 118 14 [1,4,0,7,12,9,11,3,0,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step150857 : Forces 14 118 14 [1,4,13,7,12,9,11,3,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150858 : Forces 14 118 14 [1,4,0,7,12,9,11,3,13,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step150859 : Forces 14 118 14 [1,4,0,7,12,9,11,3,0,13,10,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step114049 : Forces 14 118 13 [1,4,0,7,12,9,11,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step150856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150858⟩, step150859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150860 : Forces 14 118 14 [1,4,0,7,0,9,11,3,12,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150861 : Forces 14 118 14 [1,4,13,7,0,9,11,3,12,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150862 : Forces 14 118 14 [1,4,0,7,13,9,11,3,12,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step150863 : Forces 14 118 14 [1,4,0,7,0,9,11,3,12,13,10,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step114050 : Forces 14 118 13 [1,4,0,7,0,9,11,3,12,0,10,6,2] [] Required := by
  refine splitGap ?_ step150860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150861⟩, True.intro⟩, step150862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114051 : Forces 14 118 13 [1,4,0,7,0,9,11,3,0,12,10,6,2] [] Required := by
  refine priced 10000 [(217,p 0x6cd4a05a4e292626414834518828c2),(1305,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step67584 : Forces 14 118 12 [1,4,0,7,0,9,11,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step114047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114048⟩, True.intro⟩, step114049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114050⟩, step114051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114052 : Forces 14 118 13 [1,4,0,7,0,9,0,3,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114053 : Forces 14 118 13 [1,4,12,7,0,9,0,3,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step114054 : Forces 14 118 13 [1,4,0,7,12,9,0,3,11,0,10,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step150864 : Forces 14 118 14 [1,4,0,7,0,9,12,3,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150865 : Forces 14 118 14 [1,4,13,7,0,9,12,3,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150866 : Forces 14 118 14 [1,4,0,7,13,9,12,3,11,0,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c528c34618830c2),(1,p 0x529424318818c2)] ?_
  decide +kernel

theorem step150867 : Forces 14 118 14 [1,4,0,7,0,9,12,3,11,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step114055 : Forces 14 118 13 [1,4,0,7,0,9,12,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step150864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150865⟩, True.intro⟩, step150866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114056 : Forces 14 118 13 [1,4,0,7,0,9,0,3,11,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67585 : Forces 14 118 12 [1,4,0,7,0,9,0,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step114052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114053⟩, True.intro⟩, step114054⟩, True.intro⟩, step114055⟩, True.intro⟩, True.intro⟩, step114056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114057 : Forces 14 118 13 [1,4,0,7,0,9,0,3,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step114058 : Forces 14 118 13 [1,4,12,7,0,9,0,3,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step114059 : Forces 14 118 13 [1,4,0,7,12,9,0,3,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step114060 : Forces 14 118 13 [1,4,0,7,0,9,12,3,0,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step114061 : Forces 14 118 13 [1,4,0,7,0,9,0,3,12,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67586 : Forces 14 118 12 [1,4,0,7,0,9,0,3,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step114057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114058⟩, True.intro⟩, step114059⟩, True.intro⟩, step114060⟩, True.intro⟩, step114061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35586 : Forces 14 118 11 [1,4,0,7,0,9,0,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step67581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67582⟩, True.intro⟩, step67583⟩, True.intro⟩, step67584⟩, True.intro⟩, step67585⟩, step67586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18889 : Forces 14 118 10 [1,4,0,7,0,9,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35581⟩, True.intro⟩, step35582⟩, True.intro⟩, step35583⟩, True.intro⟩, step35584⟩, step35585⟩, step35586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35587 : Forces 14 118 11 [1,4,0,7,0,0,9,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step35588 : Forces 14 118 11 [1,4,10,7,0,0,9,3,0,0,0,6,2] [] Required := by
  refine priced 10001 [(51,p 0x6db54a4a0524e4d118a40a51852882942),(636,p 0x6db54a4a04a4e44f18a40a51852882942),(76,p 0x6db54a4a04a4e44d14a40a51852882942),(586,p 0xdb6a94940949c89a2948),(50,p 0xdaea94940949c89a2948),(408,p 0xdaaa94940949c89a2948),(25,p 0x1b55325281e314a),(407,p 0x1755325281e314a)] ?_
  decide +kernel

theorem step67587 : Forces 14 118 12 [1,4,0,7,10,0,9,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step67588 : Forces 14 118 12 [1,4,11,7,10,0,9,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step67589 : Forces 14 118 12 [1,4,0,7,10,11,9,3,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xdb6b94940a49c4a4c2c518828c2),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step67590 : Forces 14 118 12 [1,4,0,7,10,0,9,3,11,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d98a48b520528e4c831441882c518828c2),(371,p 0x36d96a48b520528e4c831439882c518828c2),(370,p 0x36d96a48a520528e4c831431882c518828c2),(1111,p 0x5ad6)] ?_
  decide +kernel

theorem step67591 : Forces 14 118 12 [1,4,0,7,10,0,9,3,0,11,0,6,2] [] Required := by
  refine priced 10001 [(654,p 0x366ad46cb4a0524e4c831441882c518828c2),(65,p 0x366ad45ca4a0524e44831439882c518828c2),(327,p 0x366ad454a4a0524e44831439882c518828c2),(65,p 0x1b356a2a5250292722398a2c518828c2)] ?_
  decide +kernel

theorem step67592 : Forces 14 118 12 [1,4,0,7,10,0,9,3,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step35589 : Forces 14 118 11 [1,4,0,7,10,0,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67588⟩, True.intro⟩, True.intro⟩, step67589⟩, True.intro⟩, True.intro⟩, step67590⟩, step67591⟩, step67592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35590 : Forces 14 118 11 [1,4,0,7,0,10,9,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step67593 : Forces 14 118 12 [1,4,0,7,0,0,9,3,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step67594 : Forces 14 118 12 [1,4,11,7,0,0,9,3,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step67595 : Forces 14 118 12 [1,4,0,7,11,0,9,3,10,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d98a48b520528e4c831441882c518828c2),(371,p 0x36d96a48b520528e4c831439882c518828c2),(370,p 0x36d96a48a520528e4c831431882c518828c2),(1111,p 0x5ad6)] ?_
  decide +kernel

theorem step67596 : Forces 14 118 12 [1,4,0,7,0,11,9,3,10,0,0,6,2] [] Required := by
  refine priced 9997 [(370,p 0x36d9aa48d5205a8e294626494834618830c2),(371,p 0xdb6529229481e314824418820c2),(555,p 0xdae529229481a314824418820c2),(741,p 0x5ad6)] ?_
  decide +kernel

theorem step67597 : Forces 14 118 12 [1,4,0,7,0,0,9,3,10,11,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x1b356a16b48b5a09a231482c518820c2)] ?_
  decide +kernel

theorem step67598 : Forces 14 118 12 [1,4,0,7,0,0,9,3,10,0,11,6,2] [] Required := by
  refine priced 10006 [(455,p 0x1b35491aa40b51c9a6414834518828c2),(909,p 0xb94a48a52089a294824418820c2),(909,p 0x1a294a),(454,p 0x294a)] ?_
  decide +kernel

theorem step35591 : Forces 14 118 11 [1,4,0,7,0,0,9,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step67593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67594⟩, True.intro⟩, step67595⟩, step67596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67597⟩, step67598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67599 : Forces 14 118 12 [1,4,0,7,0,0,9,3,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step67600 : Forces 14 118 12 [1,4,11,7,0,0,9,3,0,10,0,6,2] [] Required := by
  refine priced 10001 [(120,p 0x366ad45ca4a0524e45118a40a51852882942),(241,p 0x366ad45ca4a0524e44f18a40a51852882942),(121,p 0x366ad454a4a0524e44f18a40a51852882942),(602,p 0x6cd5a8a94940949c89e3148),(362,p 0x6cd5a8a94940949c89a2948),(964,p 0x5ad64c94a07962948)] ?_
  decide +kernel

theorem step67601 : Forces 14 118 12 [1,4,0,7,11,0,9,3,0,10,0,6,2] [] Required := by
  refine priced 10000 [(74,p 0x366ad46cd4a05a4e4c831441882c518828c2),(667,p 0x366ad45cb4a0524e4c831441882c518828c2),(370,p 0x366ad45cb4a0524e44831431882c518828c2),(741,p 0x5ad6)] ?_
  decide +kernel

theorem step67602 : Forces 14 118 12 [1,4,0,7,0,11,9,3,0,10,0,6,2] [] Required := by
  refine priced 10001 [(267,p 0x366ad46cd4a05a4e292626414834618830c2),(133,p 0x366ad45ca4a0524e25262239482c518828c2),(933,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step67603 : Forces 14 118 12 [1,4,0,7,0,0,9,3,11,10,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x1b356a16b48b5a09a231482c518820c2)] ?_
  decide +kernel

theorem step67604 : Forces 14 118 12 [1,4,0,7,0,0,9,3,0,10,11,6,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a241482c518828c2),(577,p 0xa94940949c89e314824418820c2),(64,p 0xa94940949c89a294824418820c2),(513,p 0x294a)] ?_
  decide +kernel

theorem step35592 : Forces 14 118 11 [1,4,0,7,0,0,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step67599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67600⟩, True.intro⟩, step67601⟩, step67602⟩, True.intro⟩, True.intro⟩, step67603⟩, True.intro⟩, step67604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67605 : Forces 14 118 12 [1,4,0,7,0,0,9,3,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step67606 : Forces 14 118 12 [1,4,11,7,0,0,9,3,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step67607 : Forces 14 118 12 [1,4,0,7,11,0,9,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step150868 : Forces 14 118 14 [1,4,0,7,0,11,9,3,0,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step150869 : Forces 14 118 14 [1,4,13,7,0,11,9,3,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150870 : Forces 14 118 14 [1,4,0,7,13,11,9,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step150871 : Forces 14 118 14 [1,4,0,7,0,11,9,3,13,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step150872 : Forces 14 118 14 [1,4,0,7,0,11,9,3,0,13,10,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step114062 : Forces 14 118 13 [1,4,0,7,0,11,9,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step150868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150869⟩, True.intro⟩, step150870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150871⟩, step150872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67608 : Forces 14 118 12 [1,4,0,7,0,11,9,3,0,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step114062
  decide +kernel

theorem step150873 : Forces 14 118 14 [1,4,0,7,0,0,9,3,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step150874 : Forces 14 118 14 [1,4,13,7,0,0,9,3,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step177773 : Forces 14 118 16 [1,4,0,7,13,0,9,3,11,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step177774 : Forces 14 118 16 [1,4,15,7,13,0,9,3,11,0,10,6,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step185736 : Forces 14 118 18 [1,4,0,7,13,15,9,3,11,0,10,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185737 : Forces 14 118 18 [1,4,17,7,13,15,9,3,11,0,10,6,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step185738 : Forces 14 118 18 [1,4,0,7,13,15,9,3,11,17,10,6,2] [] Required := by
  refine collision 3 6 9 13 35 ?_
  decide +kernel

theorem step183384 : Forces 14 118 17 [1,4,0,7,13,15,9,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step185736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177775 : Forces 14 118 16 [1,4,0,7,13,15,9,3,11,0,10,6,2] [] Required := by
  refine advance 10 12 ?_ step183384
  decide +kernel

theorem step177776 : Forces 14 118 16 [1,4,0,7,13,0,9,3,11,15,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step168446 : Forces 14 118 15 [1,4,0,7,13,0,9,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step177773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177774⟩, True.intro⟩, True.intro⟩, step177775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150875 : Forces 14 118 14 [1,4,0,7,13,0,9,3,11,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step168446
  decide +kernel

theorem step177777 : Forces 14 118 16 [1,4,0,7,0,13,9,3,11,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step177778 : Forces 14 118 16 [1,4,15,7,0,13,9,3,11,0,10,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step177779 : Forces 14 118 16 [1,4,0,7,15,13,9,3,11,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step177780 : Forces 14 118 16 [1,4,0,7,0,13,9,3,11,15,10,6,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step168447 : Forces 14 118 15 [1,4,0,7,0,13,9,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step177777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177778⟩, True.intro⟩, step177779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150876 : Forces 14 118 14 [1,4,0,7,0,13,9,3,11,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step168447
  decide +kernel

theorem step150877 : Forces 14 118 14 [1,4,0,7,0,0,9,3,11,13,10,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step114063 : Forces 14 118 13 [1,4,0,7,0,0,9,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step150873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150874⟩, True.intro⟩, step150875⟩, step150876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67609 : Forces 14 118 12 [1,4,0,7,0,0,9,3,11,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step114063
  decide +kernel

theorem step67610 : Forces 14 118 12 [1,4,0,7,0,0,9,3,0,11,10,6,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a241482c518828c2),(577,p 0xa94940949c89e314824418820c2),(64,p 0xa94940949c89a294824418820c2),(513,p 0x294a)] ?_
  decide +kernel

theorem step35593 : Forces 14 118 11 [1,4,0,7,0,0,9,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step67605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67606⟩, True.intro⟩, step67607⟩, step67608⟩, True.intro⟩, True.intro⟩, step67609⟩, step67610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18890 : Forces 14 118 10 [1,4,0,7,0,0,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35588⟩, True.intro⟩, step35589⟩, step35590⟩, True.intro⟩, True.intro⟩, step35591⟩, step35592⟩, step35593⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
