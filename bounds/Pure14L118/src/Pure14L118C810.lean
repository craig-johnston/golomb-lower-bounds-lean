import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11019 : Forces 14 118 9 [1,0,0,0,4,0,0,7,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055320c51e6962882),(2,p 0x1b356a2a52504d11cc51a4922082),(2,p 0x356b264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38379 : Forces 14 118 11 [1,8,0,0,4,0,0,7,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step72717 : Forces 14 118 12 [1,8,10,0,4,0,0,7,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72718 : Forces 14 118 12 [1,8,10,11,4,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119784 : Forces 14 118 13 [1,8,10,0,4,11,0,7,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119785 : Forces 14 118 13 [1,8,10,12,4,11,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119786 : Forces 14 118 13 [1,8,10,0,4,11,12,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step119787 : Forces 14 118 13 [1,8,10,0,4,11,0,7,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step119788 : Forces 14 118 13 [1,8,10,0,4,11,0,7,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step72719 : Forces 14 118 12 [1,8,10,0,4,11,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119785⟩, True.intro⟩, True.intro⟩, step119786⟩, True.intro⟩, step119787⟩, True.intro⟩, step119788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72720 : Forces 14 118 12 [1,8,10,0,4,0,11,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step72721 : Forces 14 118 12 [1,8,10,0,4,0,0,7,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step72722 : Forces 14 118 12 [1,8,10,0,4,0,0,7,0,6,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x2a525044f1cc5162906),(1,p 0x2a4a5044f1cc5162906),(1,p 0xa9294113463142908)] ?_
  decide +kernel

theorem step38380 : Forces 14 118 11 [1,8,10,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72718⟩, True.intro⟩, step72719⟩, step72720⟩, True.intro⟩, step72721⟩, True.intro⟩, step72722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38381 : Forces 14 118 11 [1,8,0,10,4,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step72723 : Forces 14 118 12 [1,8,0,0,4,10,0,7,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step119789 : Forces 14 118 13 [1,8,11,0,4,10,0,7,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119790 : Forces 14 118 13 [1,8,11,12,4,10,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119791 : Forces 14 118 13 [1,8,11,0,4,10,12,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step119792 : Forces 14 118 13 [1,8,11,0,4,10,0,7,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step119793 : Forces 14 118 13 [1,8,11,0,4,10,0,7,0,6,12,3,2] [] Required := by
  refine priced 10003 [(385,p 0x6cb4a0990730839468c41852082902),(769,p 0x1529282241cc1ce51a2906),(1154,p 0x2a4a504473982908)] ?_
  decide +kernel

theorem step72724 : Forces 14 118 12 [1,8,11,0,4,10,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119790⟩, True.intro⟩, True.intro⟩, step119791⟩, True.intro⟩, step119792⟩, True.intro⟩, step119793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72725 : Forces 14 118 12 [1,8,0,11,4,10,0,7,0,6,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x366ad46cb4a0a92730839439c834518828c2),(185,p 0x366ad464a4a0990730839439c834518828c2),(185,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step72726 : Forces 14 118 12 [1,8,0,0,4,10,11,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(139,p 0xd9ab515292812938d2c418820c2),(972,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step72727 : Forces 14 118 12 [1,8,0,0,4,10,0,7,11,6,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step72728 : Forces 14 118 12 [1,8,0,0,4,10,0,7,0,6,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38382 : Forces 14 118 11 [1,8,0,0,4,10,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72724⟩, step72725⟩, True.intro⟩, True.intro⟩, step72726⟩, True.intro⟩, step72727⟩, True.intro⟩, step72728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72729 : Forces 14 118 12 [1,8,0,0,4,0,10,7,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119794 : Forces 14 118 13 [1,8,11,0,4,0,10,7,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119795 : Forces 14 118 13 [1,8,11,12,4,0,10,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step153759 : Forces 14 118 14 [1,8,11,0,4,12,10,7,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153760 : Forces 14 118 14 [1,8,11,13,4,12,10,7,0,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step153761 : Forces 14 118 14 [1,8,11,0,4,12,10,7,13,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step153762 : Forces 14 118 14 [1,8,11,0,4,12,10,7,0,6,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119796 : Forces 14 118 13 [1,8,11,0,4,12,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153761⟩, True.intro⟩, step153762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119797 : Forces 14 118 13 [1,8,11,0,4,0,10,7,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step119798 : Forces 14 118 13 [1,8,11,0,4,0,10,7,0,6,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72730 : Forces 14 118 12 [1,8,11,0,4,0,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119795⟩, True.intro⟩, step119796⟩, True.intro⟩, True.intro⟩, step119797⟩, True.intro⟩, step119798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72731 : Forces 14 118 12 [1,8,0,11,4,0,10,7,0,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step72732 : Forces 14 118 12 [1,8,0,0,4,11,10,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(139,p 0xd9ab515292812938d2c418820c2),(972,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step72733 : Forces 14 118 12 [1,8,0,0,4,0,10,7,11,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step72734 : Forces 14 118 12 [1,8,0,0,4,0,10,7,0,6,11,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step38383 : Forces 14 118 11 [1,8,0,0,4,0,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72730⟩, step72731⟩, True.intro⟩, step72732⟩, True.intro⟩, True.intro⟩, step72733⟩, True.intro⟩, step72734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38384 : Forces 14 118 11 [1,8,0,0,4,0,0,7,10,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step38385 : Forces 14 118 11 [1,8,0,0,4,0,0,7,0,6,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525282268c628b1c318818c2),(1,p 0x4a5244d18c51618c6)] ?_
  decide +kernel

theorem step20689 : Forces 14 118 10 [1,8,0,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38380⟩, step38381⟩, True.intro⟩, step38382⟩, step38383⟩, True.intro⟩, step38384⟩, True.intro⟩, step38385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11020 : Forces 14 118 9 [1,8,0,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20689
  decide +kernel

theorem step20690 : Forces 14 118 10 [1,0,8,0,4,0,0,7,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72735 : Forces 14 118 12 [1,9,8,0,4,0,0,7,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72736 : Forces 14 118 12 [1,9,8,11,4,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119799 : Forces 14 118 13 [1,9,8,0,4,11,0,7,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119800 : Forces 14 118 13 [1,9,8,12,4,11,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153763 : Forces 14 118 14 [1,9,8,0,4,11,12,7,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153764 : Forces 14 118 14 [1,9,8,13,4,11,12,7,0,6,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step153765 : Forces 14 118 14 [1,9,8,0,4,11,12,7,13,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step153766 : Forces 14 118 14 [1,9,8,0,4,11,12,7,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119801 : Forces 14 118 13 [1,9,8,0,4,11,12,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153765⟩, True.intro⟩, step153766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119802 : Forces 14 118 13 [1,9,8,0,4,11,0,7,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119803 : Forces 14 118 13 [1,9,8,0,4,11,0,7,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72737 : Forces 14 118 12 [1,9,8,0,4,11,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119800⟩, True.intro⟩, True.intro⟩, step119801⟩, True.intro⟩, step119802⟩, True.intro⟩, step119803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72738 : Forces 14 118 12 [1,9,8,0,4,0,11,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step72739 : Forces 14 118 12 [1,9,8,0,4,0,0,7,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step72740 : Forces 14 118 12 [1,9,8,0,4,0,0,7,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step38386 : Forces 14 118 11 [1,9,8,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72736⟩, True.intro⟩, step72737⟩, step72738⟩, True.intro⟩, step72739⟩, True.intro⟩, step72740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20691 : Forces 14 118 10 [1,9,8,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38386
  decide +kernel

theorem step20692 : Forces 14 118 10 [1,0,8,9,4,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20693 : Forces 14 118 10 [1,0,8,0,4,9,0,7,0,6,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20694 : Forces 14 118 10 [1,0,8,0,4,0,9,7,0,6,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20695 : Forces 14 118 10 [1,0,8,0,4,0,0,7,9,6,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20696 : Forces 14 118 10 [1,0,8,0,4,0,0,7,0,6,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step11021 : Forces 14 118 9 [1,0,8,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20691⟩, True.intro⟩, step20692⟩, True.intro⟩, step20693⟩, step20694⟩, True.intro⟩, step20695⟩, True.intro⟩, step20696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11022 : Forces 14 118 9 [1,0,0,8,4,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d282a99062883106962882),(2,p 0xd9ab51b2d282a99062873106962882),(1,p 0xd9ab51929282689062873106962882)] ?_
  decide +kernel

theorem step11023 : Forces 14 118 9 [1,0,0,0,4,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11024 : Forces 14 118 9 [1,0,0,0,4,0,8,7,0,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11025 : Forces 14 118 9 [1,0,0,0,4,0,0,7,8,6,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a45ad055320c51e6962882),(217,p 0x6ad644f18c51238e1882)] ?_
  decide +kernel

theorem step11026 : Forces 14 118 9 [1,0,0,0,4,0,0,7,0,6,8,3,2] [] Required := by
  refine priced 10004 [(197,p 0x366a5055320c5226962882),(618,p 0x365a5055120c51e6962882),(84,p 0x264a504511cc51a38e1882),(505,p 0x264a5044f18c51238e1882),(85,p 0x4a5244f18c51238a1082)] ?_
  decide +kernel

theorem step4688 : Forces 14 118 8 [1,0,0,0,4,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11020⟩, step11021⟩, step11022⟩, True.intro⟩, step11023⟩, step11024⟩, True.intro⟩, step11025⟩, True.intro⟩, step11026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4689 : Forces 14 118 8 [1,0,0,0,4,0,0,0,7,6,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x1b356a1ab49b55524c51e6962882),(658,p 0x1b356a1ab49755320c51e6962882),(64,p 0x1b356a1ab49755320c51a6962882),(191,p 0x1b356a1ab49555320c51a5922082),(42,p 0x1b356a16b49544f1cc51638e1882),(191,p 0xf34631438a1082)] ?_
  decide +kernel

theorem step4690 : Forces 14 118 8 [1,0,0,0,4,0,0,0,0,6,7,3,2] [] Required := by
  refine priced 10000 [(593,p 0x6d74d320c51e5962882),(85,p 0x5d74d31cc51a5922082),(169,p 0x5d54d31cc51a4922082),(170,p 0x5d34d11cc51a4922082),(169,p 0x4d344f18c51648e1882),(424,p 0x4d344f18c51638e1882),(85,p 0x134cf18c61238a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step4691 : Forces 14 118 8 [1,0,0,0,4,0,0,0,0,0,6,3,2] [7] Required := by
  refine priced 58 [(4,p 0x1b6d755320c51e6962882),(2,p 0x1b5554d11cc51a4922082),(2,p 0x154d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4692 : Forces 14 118 8 [1,7,0,0,4,0,0,0,0,0,6,3,2] [] Required := by
  refine priced 9999 [(769,p 0xdb6aa6890628f2c518828c2),(769,p 0xca69a268c628b1c318818c2),(770,p 0x154d13cd18c51218c6),(769,p 0x2689e318c),(769,p 0x9a239ce)] ?_
  decide +kernel

theorem step4693 : Forces 14 118 8 [1,0,7,0,4,0,0,0,0,0,6,3,2] [] Required := by
  refine priced 9999 [(326,p 0xdb6daa992628f1883162882),(217,p 0xdb6aa6890628d1883162882),(218,p 0xdaa9a678e628b14830e1882),(435,p 0xdaa9a278e628b14830e1882),(543,p 0xaa69a278c628b10830e1882),(435,p 0x1344f18c60a1082)] ?_
  decide +kernel

theorem step4694 : Forces 14 118 8 [1,0,0,7,4,0,0,0,0,0,6,3,2] [] Required := by
  refine collision 3 5 10 13 11 ?_
  decide +kernel

theorem step4695 : Forces 14 118 8 [1,0,0,0,4,7,0,0,0,0,6,3,2] [] Required := by
  refine collision 4 6 10 13 11 ?_
  decide +kernel

theorem step4696 : Forces 14 118 8 [1,0,0,0,4,0,7,0,0,0,6,3,2] [] Required := by
  refine priced 10005 [(152,p 0xdb6d96839324c5226962882),(454,p 0xdb6a92839120c51e5962882),(303,p 0xdaa99283911cc51658e1882),(152,p 0xdaa99283911cc51648e1882),(303,p 0xdaa992838f1cc51648e1882),(1060,p 0x26421018c61238a1082)] ?_
  decide +kernel

theorem step4697 : Forces 14 118 8 [1,0,0,0,4,0,0,7,0,0,6,3,2] [] Required := by
  refine priced 10000 [(459,p 0xdb66a5055324c5226962882),(204,p 0xdaa4a504d11cc51a58e1882),(204,p 0xda64a5044f18c51658e1882),(868,p 0xba64a5044d18c51638e1882),(153,p 0xaa64a5044d18c51638e1882),(306,p 0x2a4a5244d18c51638a1082)] ?_
  decide +kernel

theorem step4698 : Forces 14 118 8 [1,0,0,0,4,0,0,0,7,0,6,3,2] [] Required := by
  refine priced 10001 [(227,p 0xd9aa49b55324c51e6962882),(228,p 0xd9aa49955324c51e6962882),(227,p 0xd9aa4974d320c51e6962882),(227,p 0xd9aa4954d11cc51a5922082),(909,p 0x44f18c61238a1082),(455,p 0x3c631838a1082),(227,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4699 : Forces 14 118 8 [1,0,0,0,4,0,0,0,0,7,6,3,2] [] Required := by
  refine priced 10003 [(31,p 0x6d755520c51e6962882),(550,p 0x6d755320c51e6962882),(31,p 0x6d555320c51a5922082),(137,p 0x6554d11cc51a5922082),(31,p 0x6554d11cc51a4922082),(321,p 0x5554d11cc51a4922082),(107,p 0x5554511cc51648e1882),(31,p 0x5513c731838e1882),(351,p 0x113c631838a1082),(31,p 0x10840631838a1082),(459,p 0xa1082)] ?_
  decide +kernel

theorem step2063 : Forces 14 118 7 [1,0,0,0,4,0,0,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step4691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4692⟩, step4693⟩, step4694⟩, True.intro⟩, step4695⟩, step4696⟩, step4697⟩, step4698⟩, step4699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2064 : Forces 14 118 7 [1,0,0,0,0,4,0,0,0,0,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x6db6d754939889e6962882),(2,p 0x6db5554c839879a4922082),(2,p 0x6d54d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11027 : Forces 14 118 9 [1,6,0,0,0,4,0,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step20697 : Forces 14 118 10 [1,6,8,0,0,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e62278c41852082902),(2,p 0x1b6d555320e61e68841842082102),(2,p 0x1b5534d11ce61a2108)] ?_
  decide +kernel

theorem step20698 : Forces 14 118 10 [1,6,8,9,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(370,p 0xdb6daaa9473111ca40c51862883142),(371,p 0x1b5d54d120e61a2948),(740,p 0x1b5d54d11ce61a2948),(371,p 0x1b5554d11ce61a2948),(370,p 0x6d5553447398314a),(371,p 0xaa64210)] ?_
  decide +kernel

theorem step38387 : Forces 14 118 11 [1,6,8,0,9,4,0,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839478c41852082902),(2,p 0xdb6aaa990730739468841842082102),(2,p 0x6d54d34473982108)] ?_
  decide +kernel

theorem step38388 : Forces 14 118 11 [1,6,8,10,9,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839439c8),(2,p 0x6db5554c839839ca),(2,p 0x36aa69a239cc)] ?_
  decide +kernel

theorem step38389 : Forces 14 118 11 [1,6,8,0,9,4,10,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step72741 : Forces 14 118 12 [1,6,8,0,9,4,0,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step72742 : Forces 14 118 12 [1,6,8,11,9,4,0,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step72743 : Forces 14 118 12 [1,6,8,0,9,4,11,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step119804 : Forces 14 118 13 [1,6,8,0,9,4,0,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step119805 : Forces 14 118 13 [1,6,8,12,9,4,0,10,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step119806 : Forces 14 118 13 [1,6,8,0,9,4,12,10,11,0,0,3,2] [] Required := by
  refine priced 10003 [(690,p 0x6db354914a40a51c78c41862083102),(344,p 0x1b294a162106),(2759,p 0x2e5294)] ?_
  decide +kernel

theorem step183962 : Forces 14 118 17 [1,6,8,0,9,4,0,10,11,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step183963 : Forces 14 118 17 [1,6,8,16,9,4,0,10,11,12,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step185975 : Forces 14 118 18 [1,6,8,0,9,4,16,10,11,12,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185976 : Forces 14 118 18 [1,6,8,17,9,4,16,10,11,12,0,3,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step185977 : Forces 14 118 18 [1,6,8,0,9,4,16,10,11,12,17,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step183964 : Forces 14 118 17 [1,6,8,0,9,4,16,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step185975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183965 : Forces 14 118 17 [1,6,8,0,9,4,0,10,11,12,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178927 : Forces 14 118 16 [1,6,8,0,9,4,0,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step183962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183963⟩, True.intro⟩, True.intro⟩, step183964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170164 : Forces 14 118 15 [1,6,8,0,9,4,0,10,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178927
  decide +kernel

theorem step153767 : Forces 14 118 14 [1,6,8,0,9,4,0,10,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170164
  decide +kernel

theorem step119807 : Forces 14 118 13 [1,6,8,0,9,4,0,10,11,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153767
  decide +kernel

theorem step119808 : Forces 14 118 13 [1,6,8,0,9,4,0,10,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72744 : Forces 14 118 12 [1,6,8,0,9,4,0,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step119804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119805⟩, True.intro⟩, True.intro⟩, step119806⟩, True.intro⟩, True.intro⟩, step119807⟩, step119808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119809 : Forces 14 118 13 [1,6,8,0,9,4,0,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119810 : Forces 14 118 13 [1,6,8,12,9,4,0,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119811 : Forces 14 118 13 [1,6,8,0,9,4,12,10,0,11,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cd5a8a94940949c68a41852082902),(3333,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step183966 : Forces 14 118 17 [1,6,8,0,9,4,0,10,12,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step183967 : Forces 14 118 17 [1,6,8,16,9,4,0,10,12,11,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step185978 : Forces 14 118 18 [1,6,8,0,9,4,16,10,12,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185979 : Forces 14 118 18 [1,6,8,17,9,4,16,10,12,11,0,3,2] [] Required := by
  refine collision 2 6 6 9 38 ?_
  decide +kernel

theorem step185980 : Forces 14 118 18 [1,6,8,0,9,4,16,10,12,11,17,3,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step183968 : Forces 14 118 17 [1,6,8,0,9,4,16,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step185978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185981 : Forces 14 118 18 [1,6,8,0,9,4,0,10,12,11,16,3,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step185982 : Forces 14 118 18 [1,6,8,17,9,4,0,10,12,11,16,3,2] [] Required := by
  refine collision 0 4 9 13 32 ?_
  decide +kernel

theorem step185983 : Forces 14 118 18 [1,6,8,0,9,4,17,10,12,11,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step183969 : Forces 14 118 17 [1,6,8,0,9,4,0,10,12,11,16,3,2] [] Required := by
  refine splitGap ?_ step185981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185982⟩, True.intro⟩, True.intro⟩, step185983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178928 : Forces 14 118 16 [1,6,8,0,9,4,0,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step183966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183967⟩, True.intro⟩, True.intro⟩, step183968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170165 : Forces 14 118 15 [1,6,8,0,9,4,0,10,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178928
  decide +kernel

theorem step153768 : Forces 14 118 14 [1,6,8,0,9,4,0,10,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170165
  decide +kernel

theorem step119812 : Forces 14 118 13 [1,6,8,0,9,4,0,10,12,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153768
  decide +kernel

theorem step119813 : Forces 14 118 13 [1,6,8,0,9,4,0,10,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72745 : Forces 14 118 12 [1,6,8,0,9,4,0,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119810⟩, True.intro⟩, True.intro⟩, step119811⟩, True.intro⟩, step119812⟩, True.intro⟩, step119813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72746 : Forces 14 118 12 [1,6,8,0,9,4,0,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38390 : Forces 14 118 11 [1,6,8,0,9,4,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72742⟩, True.intro⟩, True.intro⟩, step72743⟩, True.intro⟩, step72744⟩, step72745⟩, step72746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72747 : Forces 14 118 12 [1,6,8,0,9,4,0,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step72748 : Forces 14 118 12 [1,6,8,11,9,4,0,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step72749 : Forces 14 118 12 [1,6,8,0,9,4,11,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step119814 : Forces 14 118 13 [1,6,8,0,9,4,0,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step119815 : Forces 14 118 13 [1,6,8,12,9,4,0,11,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step119816 : Forces 14 118 13 [1,6,8,0,9,4,12,11,10,0,0,3,2] [] Required := by
  refine priced 10003 [(690,p 0x6db354914a40a51c78c41862083102),(344,p 0x1b294a162106),(2759,p 0x2e5294)] ?_
  decide +kernel

theorem step183970 : Forces 14 118 17 [1,6,8,0,9,4,0,11,10,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step183971 : Forces 14 118 17 [1,6,8,16,9,4,0,11,10,12,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step185984 : Forces 14 118 18 [1,6,8,0,9,4,16,11,10,12,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185985 : Forces 14 118 18 [1,6,8,17,9,4,16,11,10,12,0,3,2] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step185986 : Forces 14 118 18 [1,6,8,0,9,4,16,11,10,12,17,3,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step183972 : Forces 14 118 17 [1,6,8,0,9,4,16,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step185984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183973 : Forces 14 118 17 [1,6,8,0,9,4,0,11,10,12,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178929 : Forces 14 118 16 [1,6,8,0,9,4,0,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step183970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183971⟩, True.intro⟩, True.intro⟩, step183972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170166 : Forces 14 118 15 [1,6,8,0,9,4,0,11,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178929
  decide +kernel

theorem step153769 : Forces 14 118 14 [1,6,8,0,9,4,0,11,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170166
  decide +kernel

theorem step119817 : Forces 14 118 13 [1,6,8,0,9,4,0,11,10,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153769
  decide +kernel

theorem step119818 : Forces 14 118 13 [1,6,8,0,9,4,0,11,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72750 : Forces 14 118 12 [1,6,8,0,9,4,0,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119815⟩, True.intro⟩, True.intro⟩, step119816⟩, True.intro⟩, True.intro⟩, step119817⟩, step119818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119819 : Forces 14 118 13 [1,6,8,0,9,4,0,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step119820 : Forces 14 118 13 [1,6,8,12,9,4,0,0,10,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step119821 : Forces 14 118 13 [1,6,8,0,9,4,12,0,10,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step183974 : Forces 14 118 17 [1,6,8,0,9,4,0,12,10,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step183975 : Forces 14 118 17 [1,6,8,16,9,4,0,12,10,11,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step185987 : Forces 14 118 18 [1,6,8,0,9,4,16,12,10,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185988 : Forces 14 118 18 [1,6,8,17,9,4,16,12,10,11,0,3,2] [] Required := by
  refine collision 2 6 6 9 38 ?_
  decide +kernel

theorem step185989 : Forces 14 118 18 [1,6,8,0,9,4,16,12,10,11,17,3,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step183976 : Forces 14 118 17 [1,6,8,0,9,4,16,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step185987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183977 : Forces 14 118 17 [1,6,8,0,9,4,0,12,10,11,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178930 : Forces 14 118 16 [1,6,8,0,9,4,0,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step183974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183975⟩, True.intro⟩, True.intro⟩, step183976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170167 : Forces 14 118 15 [1,6,8,0,9,4,0,12,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178930
  decide +kernel

theorem step153770 : Forces 14 118 14 [1,6,8,0,9,4,0,12,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170167
  decide +kernel

theorem step119822 : Forces 14 118 13 [1,6,8,0,9,4,0,12,10,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153770
  decide +kernel

theorem step119823 : Forces 14 118 13 [1,6,8,0,9,4,0,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72751 : Forces 14 118 12 [1,6,8,0,9,4,0,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119820⟩, True.intro⟩, True.intro⟩, step119821⟩, step119822⟩, True.intro⟩, True.intro⟩, step119823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72752 : Forces 14 118 12 [1,6,8,0,9,4,0,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38391 : Forces 14 118 11 [1,6,8,0,9,4,0,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72748⟩, True.intro⟩, True.intro⟩, step72749⟩, step72750⟩, True.intro⟩, step72751⟩, step72752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72753 : Forces 14 118 12 [1,6,8,0,9,4,0,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step72754 : Forces 14 118 12 [1,6,8,11,9,4,0,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step72755 : Forces 14 118 12 [1,6,8,0,9,4,11,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step119824 : Forces 14 118 13 [1,6,8,0,9,4,0,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119825 : Forces 14 118 13 [1,6,8,12,9,4,0,11,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119826 : Forces 14 118 13 [1,6,8,0,9,4,12,11,0,10,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cd5a8a94940949c68a41852082902),(3333,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step183978 : Forces 14 118 17 [1,6,8,0,9,4,0,11,12,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step183979 : Forces 14 118 17 [1,6,8,16,9,4,0,11,12,10,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step185990 : Forces 14 118 18 [1,6,8,0,9,4,16,11,12,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185991 : Forces 14 118 18 [1,6,8,17,9,4,16,11,12,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step185992 : Forces 14 118 18 [1,6,8,0,9,4,16,11,12,10,17,3,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step183980 : Forces 14 118 17 [1,6,8,0,9,4,16,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step185990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185993 : Forces 14 118 18 [1,6,8,0,9,4,0,11,12,10,16,3,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step185994 : Forces 14 118 18 [1,6,8,17,9,4,0,11,12,10,16,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step185995 : Forces 14 118 18 [1,6,8,0,9,4,17,11,12,10,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step183981 : Forces 14 118 17 [1,6,8,0,9,4,0,11,12,10,16,3,2] [] Required := by
  refine splitGap ?_ step185993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185994⟩, True.intro⟩, True.intro⟩, step185995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178931 : Forces 14 118 16 [1,6,8,0,9,4,0,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step183978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183979⟩, True.intro⟩, True.intro⟩, step183980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170168 : Forces 14 118 15 [1,6,8,0,9,4,0,11,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178931
  decide +kernel

theorem step153771 : Forces 14 118 14 [1,6,8,0,9,4,0,11,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170168
  decide +kernel

theorem step119827 : Forces 14 118 13 [1,6,8,0,9,4,0,11,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153771
  decide +kernel

theorem step119828 : Forces 14 118 13 [1,6,8,0,9,4,0,11,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72756 : Forces 14 118 12 [1,6,8,0,9,4,0,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119825⟩, True.intro⟩, True.intro⟩, step119826⟩, True.intro⟩, step119827⟩, True.intro⟩, step119828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119829 : Forces 14 118 13 [1,6,8,0,9,4,0,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step119830 : Forces 14 118 13 [1,6,8,12,9,4,0,0,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step119831 : Forces 14 118 13 [1,6,8,0,9,4,12,0,11,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step183982 : Forces 14 118 17 [1,6,8,0,9,4,0,12,11,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step183983 : Forces 14 118 17 [1,6,8,16,9,4,0,12,11,10,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step185996 : Forces 14 118 18 [1,6,8,0,9,4,16,12,11,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185997 : Forces 14 118 18 [1,6,8,17,9,4,16,12,11,10,0,3,2] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step185998 : Forces 14 118 18 [1,6,8,0,9,4,16,12,11,10,17,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step183984 : Forces 14 118 17 [1,6,8,0,9,4,16,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step185996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183985 : Forces 14 118 17 [1,6,8,0,9,4,0,12,11,10,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178932 : Forces 14 118 16 [1,6,8,0,9,4,0,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step183982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183983⟩, True.intro⟩, True.intro⟩, step183984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170169 : Forces 14 118 15 [1,6,8,0,9,4,0,12,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178932
  decide +kernel

theorem step153772 : Forces 14 118 14 [1,6,8,0,9,4,0,12,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170169
  decide +kernel

theorem step119832 : Forces 14 118 13 [1,6,8,0,9,4,0,12,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153772
  decide +kernel

theorem step119833 : Forces 14 118 13 [1,6,8,0,9,4,0,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72757 : Forces 14 118 12 [1,6,8,0,9,4,0,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119830⟩, True.intro⟩, True.intro⟩, step119831⟩, step119832⟩, True.intro⟩, True.intro⟩, step119833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72758 : Forces 14 118 12 [1,6,8,0,9,4,0,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38392 : Forces 14 118 11 [1,6,8,0,9,4,0,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72754⟩, True.intro⟩, True.intro⟩, step72755⟩, step72756⟩, step72757⟩, True.intro⟩, step72758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38393 : Forces 14 118 11 [1,6,8,0,9,4,0,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20699 : Forces 14 118 10 [1,6,8,0,9,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38388⟩, True.intro⟩, True.intro⟩, step38389⟩, step38390⟩, step38391⟩, step38392⟩, step38393⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
