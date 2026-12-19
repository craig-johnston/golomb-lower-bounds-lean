import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8912 : Forces 14 118 9 [1,0,5,0,3,0,0,7,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34068 : Forces 14 118 11 [1,8,5,0,3,0,0,7,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step34069 : Forces 14 118 11 [1,8,5,10,3,0,0,7,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step34070 : Forces 14 118 11 [1,8,5,0,3,10,0,7,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step65067 : Forces 14 118 12 [1,8,5,0,3,0,10,7,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65068 : Forces 14 118 12 [1,8,5,11,3,0,10,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step65069 : Forces 14 118 12 [1,8,5,0,3,11,10,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step112025 : Forces 14 118 13 [1,8,5,0,3,0,10,7,11,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step112026 : Forces 14 118 13 [1,8,5,12,3,0,10,7,11,0,0,4,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step112027 : Forces 14 118 13 [1,8,5,0,3,12,10,7,11,0,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step112028 : Forces 14 118 13 [1,8,5,0,3,0,10,7,11,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931468c41852082902)] ?_
  decide +kernel

theorem step112029 : Forces 14 118 13 [1,8,5,0,3,0,10,7,11,0,12,4,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step65070 : Forces 14 118 12 [1,8,5,0,3,0,10,7,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step112025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112026⟩, True.intro⟩, step112027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112028⟩, step112029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112030 : Forces 14 118 13 [1,8,5,0,3,0,10,7,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112031 : Forces 14 118 13 [1,8,5,12,3,0,10,7,0,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step112032 : Forces 14 118 13 [1,8,5,0,3,12,10,7,0,11,0,4,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a365250292712930949478e41862083102),(624,p 0x6cd5a8a94940949c68a41852082902),(3438,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step177562 : Forces 14 118 16 [1,8,5,0,3,0,10,7,12,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177563 : Forces 14 118 16 [1,8,5,15,3,0,10,7,12,11,0,4,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step183207 : Forces 14 118 17 [1,8,5,0,3,15,10,7,12,11,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183208 : Forces 14 118 17 [1,8,5,16,3,15,10,7,12,11,0,4,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step186857 : Forces 14 118 22 [1,8,5,0,3,15,10,7,12,11,16,4,2] [21] Required := by
  refine priced 58 [(4,p 0x78c41852082902),(2,p 0x68841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step186858 : Forces 14 118 22 [1,8,5,21,3,15,10,7,12,11,16,4,2] [] Required := by
  refine collision 3 6 8 11 39 ?_
  decide +kernel

theorem step186846 : Forces 14 118 21 [1,8,5,0,3,15,10,7,12,11,16,4,2] [] Required := by
  refine splitGap ?_ step186857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186799 : Forces 14 118 20 [1,8,5,0,3,15,10,7,12,11,16,4,2] [] Required := by
  refine advance 10 12 ?_ step186846
  decide +kernel

theorem step186576 : Forces 14 118 19 [1,8,5,0,3,15,10,7,12,11,16,4,2] [] Required := by
  refine advance 7 9 ?_ step186799
  decide +kernel

theorem step185696 : Forces 14 118 18 [1,8,5,0,3,15,10,7,12,11,16,4,2] [] Required := by
  refine advance 4 6 ?_ step186576
  decide +kernel

theorem step183209 : Forces 14 118 17 [1,8,5,0,3,15,10,7,12,11,16,4,2] [] Required := by
  refine advance 6 8 ?_ step185696
  decide +kernel

theorem step177564 : Forces 14 118 16 [1,8,5,0,3,15,10,7,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step183207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177565 : Forces 14 118 16 [1,8,5,0,3,0,10,7,12,11,15,4,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step167910 : Forces 14 118 15 [1,8,5,0,3,0,10,7,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step177562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177563⟩, True.intro⟩, step177564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149975 : Forces 14 118 14 [1,8,5,0,3,0,10,7,12,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step167910
  decide +kernel

theorem step112033 : Forces 14 118 13 [1,8,5,0,3,0,10,7,12,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step149975
  decide +kernel

theorem step112034 : Forces 14 118 13 [1,8,5,0,3,0,10,7,0,11,12,4,2] [] Required := by
  refine priced 11 [(1,p 0x5ca4a04a4e44831468a41852082902),(2,p 0x264a503463142108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step65071 : Forces 14 118 12 [1,8,5,0,3,0,10,7,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step112030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112031⟩, True.intro⟩, step112032⟩, True.intro⟩, True.intro⟩, step112033⟩, True.intro⟩, step112034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65072 : Forces 14 118 12 [1,8,5,0,3,0,10,7,0,0,11,4,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step34071 : Forces 14 118 11 [1,8,5,0,3,0,10,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65068⟩, True.intro⟩, step65069⟩, True.intro⟩, True.intro⟩, step65070⟩, step65071⟩, step65072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65073 : Forces 14 118 12 [1,8,5,0,3,0,0,7,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step65074 : Forces 14 118 12 [1,8,5,11,3,0,0,7,10,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step65075 : Forces 14 118 12 [1,8,5,0,3,11,0,7,10,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step112035 : Forces 14 118 13 [1,8,5,0,3,0,11,7,10,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step112036 : Forces 14 118 13 [1,8,5,12,3,0,11,7,10,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step112037 : Forces 14 118 13 [1,8,5,0,3,12,11,7,10,0,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step112038 : Forces 14 118 13 [1,8,5,0,3,0,11,7,10,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931468c41852082902)] ?_
  decide +kernel

theorem step112039 : Forces 14 118 13 [1,8,5,0,3,0,11,7,10,0,12,4,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step65076 : Forces 14 118 12 [1,8,5,0,3,0,11,7,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step112035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112036⟩, True.intro⟩, step112037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112038⟩, step112039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65077 : Forces 14 118 12 [1,8,5,0,3,0,0,7,10,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step65078 : Forces 14 118 12 [1,8,5,0,3,0,0,7,10,0,11,4,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step34072 : Forces 14 118 11 [1,8,5,0,3,0,0,7,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step65073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65074⟩, True.intro⟩, step65075⟩, step65076⟩, True.intro⟩, True.intro⟩, step65077⟩, step65078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65079 : Forces 14 118 12 [1,8,5,0,3,0,0,7,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65080 : Forces 14 118 12 [1,8,5,11,3,0,0,7,0,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step65081 : Forces 14 118 12 [1,8,5,0,3,11,0,7,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step112040 : Forces 14 118 13 [1,8,5,0,3,0,11,7,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112041 : Forces 14 118 13 [1,8,5,12,3,0,11,7,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step112042 : Forces 14 118 13 [1,8,5,0,3,12,11,7,0,10,0,4,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a365250292712930949478e41862083102),(624,p 0x6cd5a8a94940949c68a41852082902),(3438,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step112043 : Forces 14 118 13 [1,8,5,0,3,0,11,7,12,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931468c41852082902)] ?_
  decide +kernel

theorem step112044 : Forces 14 118 13 [1,8,5,0,3,0,11,7,0,10,12,4,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step65082 : Forces 14 118 12 [1,8,5,0,3,0,11,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step112040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112041⟩, True.intro⟩, step112042⟩, True.intro⟩, True.intro⟩, step112043⟩, True.intro⟩, step112044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65083 : Forces 14 118 12 [1,8,5,0,3,0,0,7,11,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step65084 : Forces 14 118 12 [1,8,5,0,3,0,0,7,0,10,11,4,2] [] Required := by
  refine priced 9998 [(571,p 0xd96941544831468c41852082902),(286,p 0xb94941344831468a41852082902),(857,p 0xa9294113c73142908)] ?_
  decide +kernel

theorem step34073 : Forces 14 118 11 [1,8,5,0,3,0,0,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step65079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65080⟩, True.intro⟩, step65081⟩, step65082⟩, True.intro⟩, step65083⟩, True.intro⟩, step65084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34074 : Forces 14 118 11 [1,8,5,0,3,0,0,7,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18094 : Forces 14 118 10 [1,8,5,0,3,0,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34069⟩, True.intro⟩, step34070⟩, step34071⟩, True.intro⟩, step34072⟩, step34073⟩, step34074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8913 : Forces 14 118 9 [1,8,5,0,3,0,0,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18094
  decide +kernel

theorem step8914 : Forces 14 118 9 [1,0,5,8,3,0,0,7,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8915 : Forces 14 118 9 [1,0,5,0,3,8,0,7,0,0,0,4,2] [] Required := by
  refine priced 10005 [(341,p 0xdb6d9a941528e61272911c831a3082),(114,p 0xdb6d9a941524e612728f1c831a3082),(369,p 0xdb6b94941320e610728d1883122082),(71,p 0xdb6a94941120e610728b14830e1882),(57,p 0x1b55325282239cc10840e1882),(682,p 0xcaa4a521ce70e1882)] ?_
  decide +kernel

theorem step18095 : Forces 14 118 10 [1,0,5,0,3,0,8,7,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18096 : Forces 14 118 10 [1,9,5,0,3,0,8,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step18097 : Forces 14 118 10 [1,0,5,9,3,0,8,7,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18098 : Forces 14 118 10 [1,0,5,0,3,9,8,7,0,0,0,4,2] [] Required := by
  refine priced 9998 [(61,p 0x6db6cd4a0524e252612928f1883162882),(484,p 0x6db6cb4a0524e252612928f1883162882),(364,p 0x1b6d7292812938d1483162882),(303,p 0x36caa4a5014840e1882),(121,p 0x36aa64a5010840e1882),(515,p 0xa1082)] ?_
  decide +kernel

theorem step18099 : Forces 14 118 10 [1,0,5,0,3,0,8,7,9,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step18100 : Forces 14 118 10 [1,0,5,0,3,0,8,7,0,9,0,4,2] [] Required := by
  refine priced 10000 [(615,p 0x6cd5a8d96940a49c990628f1883162882),(154,p 0x6cd5a8b94940949c890628d1483162882),(462,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step18101 : Forces 14 118 10 [1,0,5,0,3,0,8,7,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step8916 : Forces 14 118 9 [1,0,5,0,3,0,8,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18096⟩, True.intro⟩, step18097⟩, True.intro⟩, step18098⟩, True.intro⟩, True.intro⟩, step18099⟩, step18100⟩, step18101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8917 : Forces 14 118 9 [1,0,5,0,3,0,0,7,8,0,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0xdb66a9235482a992628f1883162882),(273,p 0xdb66a922d482a992628f1883162882),(181,p 0xdb66a922d482a990628d1883162882),(273,p 0xdb65a9229482a990628d1883162882),(455,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step18102 : Forces 14 118 10 [1,0,5,0,3,0,0,7,0,8,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step65085 : Forces 14 118 12 [1,9,5,0,3,0,0,7,0,8,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65086 : Forces 14 118 12 [1,9,5,11,3,0,0,7,0,8,0,4,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step65087 : Forces 14 118 12 [1,9,5,0,3,11,0,7,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step112045 : Forces 14 118 13 [1,9,5,0,3,0,11,7,0,8,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112046 : Forces 14 118 13 [1,9,5,12,3,0,11,7,0,8,0,4,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step112047 : Forces 14 118 13 [1,9,5,0,3,12,11,7,0,8,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step112048 : Forces 14 118 13 [1,9,5,0,3,0,11,7,12,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931468c41852082902)] ?_
  decide +kernel

theorem step112049 : Forces 14 118 13 [1,9,5,0,3,0,11,7,0,8,12,4,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step65088 : Forces 14 118 12 [1,9,5,0,3,0,11,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step112045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112046⟩, True.intro⟩, step112047⟩, True.intro⟩, True.intro⟩, step112048⟩, True.intro⟩, step112049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65089 : Forces 14 118 12 [1,9,5,0,3,0,0,7,11,8,0,4,2] [] Required := by
  refine priced 9999 [(227,p 0x366ad435691ab41754a31478c41862083102),(228,p 0x366ad4356918b4154c931478c41852082902),(227,p 0x366ad4356916b4154c831478c41852082902),(227,p 0x366ad4356916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step65090 : Forces 14 118 12 [1,9,5,0,3,0,0,7,0,8,11,4,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step34075 : Forces 14 118 11 [1,9,5,0,3,0,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step65085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65086⟩, True.intro⟩, step65087⟩, step65088⟩, True.intro⟩, step65089⟩, True.intro⟩, step65090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18103 : Forces 14 118 10 [1,9,5,0,3,0,0,7,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34075
  decide +kernel

theorem step18104 : Forces 14 118 10 [1,0,5,9,3,0,0,7,0,8,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18105 : Forces 14 118 10 [1,0,5,0,3,9,0,7,0,8,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a8d9a941528e612728f1c831a3082),(1,p 0x6cd5a8b94941320e610728d1883122082),(1,p 0x6cd5a8a94941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step18106 : Forces 14 118 10 [1,0,5,0,3,0,9,7,0,8,0,4,2] [] Required := by
  refine priced 10000 [(615,p 0x6cd5a8d96940a49c990628f1883162882),(154,p 0x6cd5a8b94940949c890628d1483162882),(462,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step18107 : Forces 14 118 10 [1,0,5,0,3,0,0,7,9,8,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad22d682a990628f1883162882),(217,p 0xd5ac89e318a10840e1882)] ?_
  decide +kernel

theorem step18108 : Forces 14 118 10 [1,0,5,0,3,0,0,7,0,8,9,4,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aa92628f1c831a3082),(31,p 0x1b2d282aa92628f1c831a3082),(427,p 0x1b29282a990628d1883162882),(183,p 0x19292826990628d1883162882),(183,p 0x15292826890628b1483122082),(122,p 0x1529282688e628b1483122082),(609,p 0x1525282278c628910830e1882),(61,p 0x12948f18c60e1882)] ?_
  decide +kernel

theorem step8918 : Forces 14 118 9 [1,0,5,0,3,0,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step18102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18103⟩, True.intro⟩, step18104⟩, True.intro⟩, step18105⟩, step18106⟩, True.intro⟩, step18107⟩, True.intro⟩, step18108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8919 : Forces 14 118 9 [1,0,5,0,3,0,0,7,0,0,8,4,2] [] Required := by
  refine priced 10000 [(714,p 0x6db2d282a990628f1883162882),(357,p 0x6d325282278e628b14830e1882),(715,p 0x154c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step3720 : Forces 14 118 8 [1,0,5,0,3,0,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step8912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8913⟩, True.intro⟩, step8914⟩, True.intro⟩, step8915⟩, step8916⟩, True.intro⟩, step8917⟩, step8918⟩, step8919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8920 : Forces 14 118 9 [1,0,5,0,3,0,0,0,7,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f1883162882),(2,p 0x1b6ca524aa688e628d1083122082),(2,p 0x1b294a2689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34076 : Forces 14 118 11 [1,8,5,0,3,0,0,0,7,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step34077 : Forces 14 118 11 [1,8,5,10,3,0,0,0,7,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step34078 : Forces 14 118 11 [1,8,5,0,3,10,0,0,7,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step65091 : Forces 14 118 12 [1,8,5,0,3,0,10,0,7,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step65092 : Forces 14 118 12 [1,8,5,11,3,0,10,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step65093 : Forces 14 118 12 [1,8,5,0,3,11,10,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step112050 : Forces 14 118 13 [1,8,5,0,3,0,10,11,7,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step112051 : Forces 14 118 13 [1,8,5,12,3,0,10,11,7,0,0,4,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step112052 : Forces 14 118 13 [1,8,5,0,3,12,10,11,7,0,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step112053 : Forces 14 118 13 [1,8,5,0,3,0,10,11,7,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931468c41852082902)] ?_
  decide +kernel

theorem step112054 : Forces 14 118 13 [1,8,5,0,3,0,10,11,7,0,12,4,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step65094 : Forces 14 118 12 [1,8,5,0,3,0,10,11,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step112050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112051⟩, True.intro⟩, step112052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112053⟩, step112054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65095 : Forces 14 118 12 [1,8,5,0,3,0,10,0,7,11,0,4,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e4c831468c41852082902),(477,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step65096 : Forces 14 118 12 [1,8,5,0,3,0,10,0,7,0,11,4,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e44831468a41852082902),(769,p 0x5ca524992838f1cc5162906),(770,p 0x529425081a318a)] ?_
  decide +kernel

theorem step34079 : Forces 14 118 11 [1,8,5,0,3,0,10,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step65091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65092⟩, True.intro⟩, step65093⟩, True.intro⟩, step65094⟩, True.intro⟩, step65095⟩, step65096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34080 : Forces 14 118 11 [1,8,5,0,3,0,0,10,7,0,0,4,2] [] Required := by
  refine priced 10001 [(213,p 0x6db354918a4154c931478c41852082902),(425,p 0x6db354916a4154c931478c41852082902),(213,p 0x6db354916a4154c931468c41852082902),(426,p 0xd94a5113463142908)] ?_
  decide +kernel

theorem step34081 : Forces 14 118 11 [1,8,5,0,3,0,0,0,7,10,0,4,2] [] Required := by
  refine priced 9998 [(238,p 0x6cd5a86ad25d54c931478c41852082902),(476,p 0x6cd5a86ad25d54c831478c41852082902),(238,p 0x6cd5a86ad25d544831468a41852082902),(477,p 0x2d6b2279a318a)] ?_
  decide +kernel

theorem step34082 : Forces 14 118 11 [1,8,5,0,3,0,0,0,7,0,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18109 : Forces 14 118 10 [1,8,5,0,3,0,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step34076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34077⟩, True.intro⟩, step34078⟩, step34079⟩, step34080⟩, True.intro⟩, step34081⟩, step34082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8921 : Forces 14 118 9 [1,8,5,0,3,0,0,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18109
  decide +kernel

theorem step8922 : Forces 14 118 9 [1,0,5,8,3,0,0,0,7,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398818c3162882),(2,p 0x6db29492a9a2398a18c4122082),(2,p 0xd94a51344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8923 : Forces 14 118 9 [1,0,5,0,3,8,0,0,7,0,0,4,2] [] Required := by
  refine priced 9998 [(38,p 0xdb66a926d528e61472911c831a3082),(339,p 0xdb66a9265524e612728f18831a3082),(76,p 0xdb66a925d524e610728f1883162882),(339,p 0xdb66a925d324e610728f1883162882),(76,p 0x36b94a49344739839ca10840e1882),(377,p 0x36a94a49344739839ca10840e1882),(76,p 0x36a94a4931ce70e1882)] ?_
  decide +kernel

theorem step8924 : Forces 14 118 9 [1,0,5,0,3,0,8,0,7,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0xdb66a925ca41c992628f1883162882),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step8925 : Forces 14 118 9 [1,0,5,0,3,0,0,8,7,0,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0xdb66a9235482a992628f1883162882),(273,p 0xdb66a922d482a992628f1883162882),(181,p 0xdb66a922d482a990628d1883162882),(273,p 0xdb65a9229482a990628d1883162882),(455,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step8926 : Forces 14 118 9 [1,0,5,0,3,0,0,0,7,8,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a4baa990628f1883162882),(217,p 0x356b2689e318a10840e1882)] ?_
  decide +kernel

theorem step8927 : Forces 14 118 9 [1,0,5,0,3,0,0,0,7,0,8,4,2] [] Required := by
  refine priced 10000 [(526,p 0x6cd524baa990628f1883162882),(395,p 0x6cd524aa6890628d1483162882),(658,p 0x294a2689e318a10840e1882)] ?_
  decide +kernel

theorem step3721 : Forces 14 118 8 [1,0,5,0,3,0,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step8920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8921⟩, True.intro⟩, step8922⟩, True.intro⟩, step8923⟩, step8924⟩, step8925⟩, True.intro⟩, step8926⟩, step8927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8928 : Forces 14 118 9 [1,0,5,0,3,0,0,0,0,7,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f1883162882),(2,p 0x1b356a2aaa688e628d1083122082),(2,p 0xd5ac9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8929 : Forces 14 118 9 [1,8,5,0,3,0,0,0,0,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51b55544831468c41852082902),(1,p 0xb5ac9a279a318a),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step8930 : Forces 14 118 9 [1,0,5,8,3,0,0,0,0,7,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398818c3162882),(2,p 0x6cd5a8aaa9a2398a18c4122082),(2,p 0x6ad64d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8931 : Forces 14 118 9 [1,0,5,0,3,8,0,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ab51b55524e610728d1883162882),(417,p 0xd9ab51555120e60e728b14830e1882),(417,p 0x111ce70e1882)] ?_
  decide +kernel

theorem step8932 : Forces 14 118 9 [1,0,5,0,3,0,8,0,0,7,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0xd9ab51b54a41c990628f1883162882),(392,p 0xd9ab51b54a41c990628d1883162882),(98,p 0xd9ab51b54a41c890628d1883162882),(392,p 0xd9ab51554941c890628b14830e1882),(99,p 0xd9ab5154c841c78e628b10830e1882)] ?_
  decide +kernel

theorem step18110 : Forces 14 118 10 [1,0,5,0,3,0,0,8,0,7,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step65097 : Forces 14 118 12 [1,9,5,0,3,0,0,8,0,7,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65098 : Forces 14 118 12 [1,9,5,11,3,0,0,8,0,7,0,4,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step65099 : Forces 14 118 12 [1,9,5,0,3,11,0,8,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step112055 : Forces 14 118 13 [1,9,5,0,3,0,11,8,0,7,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112056 : Forces 14 118 13 [1,9,5,12,3,0,11,8,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step112057 : Forces 14 118 13 [1,9,5,0,3,12,11,8,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step112058 : Forces 14 118 13 [1,9,5,0,3,0,11,8,12,7,0,4,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step112059 : Forces 14 118 13 [1,9,5,0,3,0,11,8,0,7,12,4,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step65100 : Forces 14 118 12 [1,9,5,0,3,0,11,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step112055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112056⟩, True.intro⟩, step112057⟩, True.intro⟩, True.intro⟩, step112058⟩, True.intro⟩, step112059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65101 : Forces 14 118 12 [1,9,5,0,3,0,0,8,11,7,0,4,2] [] Required := by
  refine priced 9999 [(227,p 0x366ad435691ab41754a31478c41862083102),(228,p 0x366ad4356918b4154c931478c41852082902),(227,p 0x366ad4356916b4154c831478c41852082902),(227,p 0x366ad4356916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step65102 : Forces 14 118 12 [1,9,5,0,3,0,0,8,0,7,11,4,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step34083 : Forces 14 118 11 [1,9,5,0,3,0,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step65097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65098⟩, True.intro⟩, step65099⟩, step65100⟩, True.intro⟩, step65101⟩, True.intro⟩, step65102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18111 : Forces 14 118 10 [1,9,5,0,3,0,0,8,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34083
  decide +kernel

theorem step18112 : Forces 14 118 10 [1,0,5,9,3,0,0,8,0,7,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18113 : Forces 14 118 10 [1,0,5,0,3,9,0,8,0,7,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a8d9a941528e612728f1c831a3082),(1,p 0x6cd5a8b94941320e610728d1883122082),(1,p 0x6cd5a8a94941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step18114 : Forces 14 118 10 [1,0,5,0,3,0,9,8,0,7,0,4,2] [] Required := by
  refine priced 10000 [(615,p 0x6cd5a8d96940a49c990628f1883162882),(154,p 0x6cd5a8b94940949c890628d1483162882),(462,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step18115 : Forces 14 118 10 [1,0,5,0,3,0,0,8,9,7,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad22d682a990628f1883162882),(217,p 0xd5ac89e318a10840e1882)] ?_
  decide +kernel

theorem step18116 : Forces 14 118 10 [1,0,5,0,3,0,0,8,0,7,9,4,2] [] Required := by
  refine priced 9998 [(61,p 0x1b35282a992628f1883162882),(484,p 0x1b2d282a992628f1883162882),(364,p 0x17292826890628d1483162882),(303,p 0x5494a089e398a14840e1882),(121,p 0x4c94a089a318a10840e1882),(515,p 0xa1082)] ?_
  decide +kernel

theorem step8933 : Forces 14 118 9 [1,0,5,0,3,0,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step18110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18111⟩, True.intro⟩, step18112⟩, True.intro⟩, step18113⟩, step18114⟩, True.intro⟩, step18115⟩, True.intro⟩, step18116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8934 : Forces 14 118 9 [1,0,5,0,3,0,0,0,8,7,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a4baa990628f1883162882),(217,p 0x356b2689e318a10840e1882)] ?_
  decide +kernel

theorem step8935 : Forces 14 118 9 [1,0,5,0,3,0,0,0,0,7,8,4,2] [] Required := by
  refine priced 9998 [(61,p 0x36daa992628f1883162882),(484,p 0x36baa992628f1883162882),(364,p 0x2eaa6890628d1483162882),(303,p 0xaa689e398a14840e1882),(121,p 0x9a689a318a10840e1882),(61,p 0x21080a1082),(454,p 0xa1082)] ?_
  decide +kernel

theorem step3722 : Forces 14 118 8 [1,0,5,0,3,0,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step8928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8929⟩, True.intro⟩, step8930⟩, True.intro⟩, step8931⟩, step8932⟩, step8933⟩, step8934⟩, True.intro⟩, step8935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3723 : Forces 14 118 8 [1,0,5,0,3,0,0,0,0,0,7,4,2] [] Required := by
  refine priced 10001 [(521,p 0xdb6baa990628f1883162882),(208,p 0xdb6aa6890628d1883162882),(104,p 0xdaa9a678e628b14830e1882),(104,p 0xdaa9a678c628b14830e1882),(105,p 0xdaa9a278c628b14830e1882),(104,p 0xba69a278c628b10830e1882),(521,p 0x2a9a689e318a10840e1882),(104,p 0x2a9a689a318a10840e1882)] ?_
  decide +kernel

theorem step810 : Forces 14 118 6 [1,0,0,5,3,0,0,0,0,0,0,4,2] [] Required := by
  refine priced 10001 [(108,p 0x36db6baa99062883106962882),(731,p 0x36db6baa99062873106962882),(107,p 0x36daa9a689062873105962882),(43,p 0x36ba69a278c628631058e1882),(22,p 0x1b5d34d13c631458e1882),(107,p 0x1b5534d13c631438e1882),(43,p 0x1ab59144d18c50a1082),(22,p 0x1ab59120e70a1082),(43,p 0x6ad621080a1082),(763,p 0xa1082)] ?_
  decide +kernel

theorem step811 : Forces 14 118 6 [1,0,0,0,3,5,0,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(218,p 0x36db6daa51cc28e52279a3082),(363,p 0x36db6ba649cc24e51e69a3082),(54,p 0x36daaaa241cc20e51a58e1882),(236,p 0x36daa9a241cc1ce51a48e1882),(399,p 0x36baa9a239cc1ce51638e1882),(400,p 0x5d54c842038a1082),(18,p 0x5ad621080a1082),(299,p 0xa1082)] ?_
  decide +kernel

theorem step3724 : Forces 14 118 8 [1,0,0,0,3,0,5,0,0,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839320c51e6962882),(2,p 0x36daaa9283911cc51a4922082),(2,p 0x36aa6990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
