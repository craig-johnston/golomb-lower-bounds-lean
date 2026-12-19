import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27297 : Forces 14 118 11 [1,3,0,0,5,0,8,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step27298 : Forces 14 118 11 [1,3,10,0,5,0,8,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step27299 : Forces 14 118 11 [1,3,0,10,5,0,8,6,0,0,0,7,2] [] Required := by
  refine priced 10000 [(417,p 0x6db6cb4a0524e4c831441882c518828c2),(555,p 0x6db5ca4a0524e4c831439882c518828c2),(139,p 0x6db5ca4a04a4e44731431882c518828c2),(139,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step27300 : Forces 14 118 11 [1,3,0,0,5,10,8,6,0,0,0,7,2] [] Required := by
  refine priced 10002 [(185,p 0x6db6cd4a05a4e292612929134618830c2),(556,p 0x6db5ca4a0524e252612928f2c518828c2),(92,p 0x1b5d5252812938b1c318818c2),(834,p 0xdae992940b1c318818c2)] ?_
  decide +kernel

theorem step50370 : Forces 14 118 12 [1,3,0,0,5,0,8,6,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step50371 : Forces 14 118 12 [1,3,11,0,5,0,8,6,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step50372 : Forces 14 118 12 [1,3,0,11,5,0,8,6,10,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step50373 : Forces 14 118 12 [1,3,0,0,5,11,8,6,10,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step50374 : Forces 14 118 12 [1,3,0,0,5,0,8,6,10,11,0,7,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48b5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step88912 : Forces 14 118 13 [1,3,0,0,5,0,8,6,10,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step88913 : Forces 14 118 13 [1,3,12,0,5,0,8,6,10,0,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step133932 : Forces 14 118 14 [1,3,0,12,5,0,8,6,10,0,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133933 : Forces 14 118 14 [1,3,13,12,5,0,8,6,10,0,11,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step133934 : Forces 14 118 14 [1,3,0,12,5,13,8,6,10,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step133935 : Forces 14 118 14 [1,3,0,12,5,0,8,6,10,13,11,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step88914 : Forces 14 118 13 [1,3,0,12,5,0,8,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step133932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133933⟩, True.intro⟩, True.intro⟩, step133934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88915 : Forces 14 118 13 [1,3,0,0,5,12,8,6,10,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step88916 : Forces 14 118 13 [1,3,0,0,5,0,8,6,10,12,11,7,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step50375 : Forces 14 118 12 [1,3,0,0,5,0,8,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step88912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88913⟩, step88914⟩, True.intro⟩, step88915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27301 : Forces 14 118 11 [1,3,0,0,5,0,8,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step50370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50371⟩, step50372⟩, True.intro⟩, step50373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50374⟩, step50375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50376 : Forces 14 118 12 [1,3,0,0,5,0,8,6,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50377 : Forces 14 118 12 [1,3,11,0,5,0,8,6,0,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step50378 : Forces 14 118 12 [1,3,0,11,5,0,8,6,0,10,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88917 : Forces 14 118 13 [1,3,0,0,5,11,8,6,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step88918 : Forces 14 118 13 [1,3,12,0,5,11,8,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step88919 : Forces 14 118 13 [1,3,0,12,5,11,8,6,0,10,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad45ca4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step88920 : Forces 14 118 13 [1,3,0,0,5,11,8,6,12,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step88921 : Forces 14 118 13 [1,3,0,0,5,11,8,6,0,10,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step50379 : Forces 14 118 12 [1,3,0,0,5,11,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step88917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88918⟩, step88919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88920⟩, True.intro⟩, step88921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50380 : Forces 14 118 12 [1,3,0,0,5,0,8,6,11,10,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(351,p 0x1b356a1ab48b5a0990628d2c518828c2),(176,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step88922 : Forces 14 118 13 [1,3,0,0,5,0,8,6,0,10,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step133936 : Forces 14 118 14 [1,3,12,0,5,0,8,6,0,10,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step133937 : Forces 14 118 14 [1,3,12,13,5,0,8,6,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step133938 : Forces 14 118 14 [1,3,12,0,5,13,8,6,0,10,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step133939 : Forces 14 118 14 [1,3,12,0,5,0,8,6,13,10,11,7,2] [] Required := by
  refine priced 10000 [(435,p 0x44831468a41852082902),(869,p 0xf1cc5162106),(1739,p 0x3463142908)] ?_
  decide +kernel

theorem step88923 : Forces 14 118 13 [1,3,12,0,5,0,8,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step133936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133937⟩, True.intro⟩, step133938⟩, True.intro⟩, True.intro⟩, step133939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88924 : Forces 14 118 13 [1,3,0,12,5,0,8,6,0,10,11,7,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88925 : Forces 14 118 13 [1,3,0,0,5,12,8,6,0,10,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step88926 : Forces 14 118 13 [1,3,0,0,5,0,8,6,12,10,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step50381 : Forces 14 118 12 [1,3,0,0,5,0,8,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step88922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88923⟩, step88924⟩, True.intro⟩, step88925⟩, True.intro⟩, True.intro⟩, step88926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27302 : Forces 14 118 11 [1,3,0,0,5,0,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step50376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50377⟩, step50378⟩, True.intro⟩, step50379⟩, True.intro⟩, True.intro⟩, step50380⟩, True.intro⟩, step50381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50382 : Forces 14 118 12 [1,3,0,0,5,0,8,6,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50383 : Forces 14 118 12 [1,3,11,0,5,0,8,6,0,0,10,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step88927 : Forces 14 118 13 [1,3,0,11,5,0,8,6,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step88928 : Forces 14 118 13 [1,3,12,11,5,0,8,6,0,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step88929 : Forces 14 118 13 [1,3,0,11,5,12,8,6,0,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step133940 : Forces 14 118 14 [1,3,0,11,5,0,8,6,12,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133941 : Forces 14 118 14 [1,3,13,11,5,0,8,6,12,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133942 : Forces 14 118 14 [1,3,0,11,5,13,8,6,12,0,10,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step133943 : Forces 14 118 14 [1,3,0,11,5,0,8,6,12,13,10,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x4c831431882c518828c2)] ?_
  decide +kernel

theorem step88930 : Forces 14 118 13 [1,3,0,11,5,0,8,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step133940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133941⟩, True.intro⟩, True.intro⟩, step133942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88931 : Forces 14 118 13 [1,3,0,11,5,0,8,6,0,12,10,7,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step50384 : Forces 14 118 12 [1,3,0,11,5,0,8,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step88927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88928⟩, True.intro⟩, True.intro⟩, step88929⟩, True.intro⟩, True.intro⟩, step88930⟩, step88931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50385 : Forces 14 118 12 [1,3,0,0,5,11,8,6,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step50386 : Forces 14 118 12 [1,3,0,0,5,0,8,6,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step88932 : Forces 14 118 13 [1,3,0,0,5,0,8,6,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step133944 : Forces 14 118 14 [1,3,12,0,5,0,8,6,0,11,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step133945 : Forces 14 118 14 [1,3,12,13,5,0,8,6,0,11,10,7,2] [] Required := by
  refine collision 2 5 9 13 30 ?_
  decide +kernel

theorem step133946 : Forces 14 118 14 [1,3,12,0,5,13,8,6,0,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step133947 : Forces 14 118 14 [1,3,12,0,5,0,8,6,13,11,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step88933 : Forces 14 118 13 [1,3,12,0,5,0,8,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step133944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133945⟩, True.intro⟩, step133946⟩, True.intro⟩, True.intro⟩, step133947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88934 : Forces 14 118 13 [1,3,0,12,5,0,8,6,0,11,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88935 : Forces 14 118 13 [1,3,0,0,5,12,8,6,0,11,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step88936 : Forces 14 118 13 [1,3,0,0,5,0,8,6,12,11,10,7,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step50387 : Forces 14 118 12 [1,3,0,0,5,0,8,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step88932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88933⟩, step88934⟩, True.intro⟩, step88935⟩, True.intro⟩, True.intro⟩, step88936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27303 : Forces 14 118 11 [1,3,0,0,5,0,8,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step50382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50383⟩, step50384⟩, True.intro⟩, step50385⟩, True.intro⟩, True.intro⟩, step50386⟩, step50387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14291 : Forces 14 118 10 [1,3,0,0,5,0,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step27297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27298⟩, step27299⟩, True.intro⟩, step27300⟩, True.intro⟩, True.intro⟩, step27301⟩, step27302⟩, step27303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6818 : Forces 14 118 9 [1,3,0,0,5,0,8,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14291
  decide +kernel

theorem step27304 : Forces 14 118 11 [1,3,0,0,5,0,0,6,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step27305 : Forces 14 118 11 [1,3,10,0,5,0,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step27306 : Forces 14 118 11 [1,3,0,10,5,0,0,6,8,0,0,7,2] [] Required := by
  refine priced 9997 [(392,p 0x6db35491aa4154c9314418834618830c2),(196,p 0x6db354916a4154c831439882c518828c2),(392,p 0x6db2d4914a41344831431882c518828c2),(589,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step27307 : Forces 14 118 11 [1,3,0,0,5,10,0,6,8,0,0,7,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612729134618830c2),(666,p 0x1b294a1073891c318818c2)] ?_
  decide +kernel

theorem step50388 : Forces 14 118 12 [1,3,0,0,5,0,10,6,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step50389 : Forces 14 118 12 [1,3,11,0,5,0,10,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step50390 : Forces 14 118 12 [1,3,0,11,5,0,10,6,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50391 : Forces 14 118 12 [1,3,0,0,5,11,10,6,8,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step50392 : Forces 14 118 12 [1,3,0,0,5,0,10,6,8,11,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(351,p 0x1b356a1ab48b5a0990628d2c518828c2),(176,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step50393 : Forces 14 118 12 [1,3,0,0,5,0,10,6,8,0,11,7,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step27308 : Forces 14 118 11 [1,3,0,0,5,0,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step50388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50389⟩, step50390⟩, True.intro⟩, step50391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50392⟩, step50393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27309 : Forces 14 118 11 [1,3,0,0,5,0,0,6,8,10,0,7,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34518828c2),(2,p 0x6cd5a86ad22d682a990628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step27310 : Forces 14 118 11 [1,3,0,0,5,0,0,6,8,0,10,7,2] [] Required := by
  refine priced 9999 [(179,p 0x366a9235482e992629134618830c2),(357,p 0x366a9235482a992628f34518828c2),(178,p 0x366a922d482a992628f2c518828c2),(893,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step14292 : Forces 14 118 10 [1,3,0,0,5,0,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step27304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27305⟩, step27306⟩, True.intro⟩, step27307⟩, step27308⟩, True.intro⟩, True.intro⟩, step27309⟩, step27310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6819 : Forces 14 118 9 [1,3,0,0,5,0,0,6,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14292
  decide +kernel

theorem step27311 : Forces 14 118 11 [1,3,0,0,5,0,0,6,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step50394 : Forces 14 118 12 [1,3,10,0,5,0,0,6,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step50395 : Forces 14 118 12 [1,3,10,11,5,0,0,6,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step88937 : Forces 14 118 13 [1,3,10,0,5,11,0,6,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step88938 : Forces 14 118 13 [1,3,10,12,5,11,0,6,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173812 : Forces 14 118 16 [1,3,10,0,5,11,12,6,0,8,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173813 : Forces 14 118 16 [1,3,10,15,5,11,12,6,0,8,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step173814 : Forces 14 118 16 [1,3,10,0,5,11,12,6,15,8,0,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step173815 : Forces 14 118 16 [1,3,10,0,5,11,12,6,0,8,15,7,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step161132 : Forces 14 118 15 [1,3,10,0,5,11,12,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step173812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173814⟩, True.intro⟩, step173815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133948 : Forces 14 118 14 [1,3,10,0,5,11,12,6,0,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161132
  decide +kernel

theorem step88939 : Forces 14 118 13 [1,3,10,0,5,11,12,6,0,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step133948
  decide +kernel

theorem step88940 : Forces 14 118 13 [1,3,10,0,5,11,0,6,12,8,0,7,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48d5a0a94730a39488c41862083102),(2,p 0x1b356a1ab48d5a0a92730939478c41862083102),(4,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step173816 : Forces 14 118 16 [1,3,10,0,5,11,0,6,0,8,12,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step173817 : Forces 14 118 16 [1,3,10,15,5,11,0,6,0,8,12,7,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step173818 : Forces 14 118 16 [1,3,10,0,5,11,15,6,0,8,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step173819 : Forces 14 118 16 [1,3,10,0,5,11,0,6,15,8,12,7,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step161133 : Forces 14 118 15 [1,3,10,0,5,11,0,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step173816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173817⟩, True.intro⟩, True.intro⟩, step173818⟩, True.intro⟩, step173819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133949 : Forces 14 118 14 [1,3,10,0,5,11,0,6,0,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step161133
  decide +kernel

theorem step88941 : Forces 14 118 13 [1,3,10,0,5,11,0,6,0,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step133949
  decide +kernel

theorem step50396 : Forces 14 118 12 [1,3,10,0,5,11,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step88937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88938⟩, True.intro⟩, True.intro⟩, step88939⟩, True.intro⟩, step88940⟩, True.intro⟩, step88941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88942 : Forces 14 118 13 [1,3,10,0,5,0,11,6,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step88943 : Forces 14 118 13 [1,3,10,12,5,0,11,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step88944 : Forces 14 118 13 [1,3,10,0,5,12,11,6,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step88945 : Forces 14 118 13 [1,3,10,0,5,0,11,6,12,8,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831468a41852082902),(370,p 0x6cd5a85ad24c831468a41852082902),(1111,p 0x318c)] ?_
  decide +kernel

theorem step88946 : Forces 14 118 13 [1,3,10,0,5,0,11,6,0,8,12,7,2] [] Required := by
  refine priced 9999 [(833,p 0x6cb4a0524e44831468a41852082902),(278,p 0x5ca4a04a4e44831468a41852082902),(2222,p 0x318c)] ?_
  decide +kernel

theorem step50397 : Forces 14 118 12 [1,3,10,0,5,0,11,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step88942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88943⟩, True.intro⟩, step88944⟩, True.intro⟩, True.intro⟩, step88945⟩, True.intro⟩, step88946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50398 : Forces 14 118 12 [1,3,10,0,5,0,0,6,11,8,0,7,2] [] Required := by
  refine priced 10004 [(244,p 0x366ad435691ab41554931478c41862083102),(244,p 0x366ad4356918b4154c831468c41852082902),(488,p 0x366ad4316916b4154c831468a41852082902),(487,p 0x1e318c)] ?_
  decide +kernel

theorem step50399 : Forces 14 118 12 [1,3,10,0,5,0,0,6,0,8,11,7,2] [] Required := by
  refine priced 10000 [(909,p 0xb94941344831468a41852082902),(1364,p 0xa9294113463142108),(454,p 0x1294913463142108)] ?_
  decide +kernel

theorem step27312 : Forces 14 118 11 [1,3,10,0,5,0,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step50394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50395⟩, True.intro⟩, step50396⟩, step50397⟩, True.intro⟩, step50398⟩, True.intro⟩, step50399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27313 : Forces 14 118 11 [1,3,0,10,5,0,0,6,0,8,0,7,2] [] Required := by
  refine priced 10003 [(171,p 0x6cd5a8d9a94154c8314418834618830c2),(256,p 0x6cd5a8d9694154c8314418834518828c2),(342,p 0x6cd5a8d96941544831439882c518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(171,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step50400 : Forces 14 118 12 [1,3,0,0,5,10,0,6,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50401 : Forces 14 118 12 [1,3,11,0,5,10,0,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50402 : Forces 14 118 12 [1,3,0,11,5,10,0,6,0,8,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step88947 : Forces 14 118 13 [1,3,0,0,5,10,11,6,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step88948 : Forces 14 118 13 [1,3,12,0,5,10,11,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step88949 : Forces 14 118 13 [1,3,0,12,5,10,11,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step88950 : Forces 14 118 13 [1,3,0,0,5,10,11,6,12,8,0,7,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step88951 : Forces 14 118 13 [1,3,0,0,5,10,11,6,0,8,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step50403 : Forces 14 118 12 [1,3,0,0,5,10,11,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step88947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88948⟩, step88949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88950⟩, True.intro⟩, step88951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50404 : Forces 14 118 12 [1,3,0,0,5,10,0,6,11,8,0,7,2] [] Required := by
  refine priced 9998 [(308,p 0x366ad435691ab41728e614728f34618830c2),(461,p 0x366ad435691ab41528e612728f34618830c2),(154,p 0xb5ac39ce1c318818c2),(308,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step88952 : Forces 14 118 13 [1,3,0,0,5,10,0,6,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step88953 : Forces 14 118 13 [1,3,12,0,5,10,0,6,0,8,11,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step88954 : Forces 14 118 13 [1,3,0,12,5,10,0,6,0,8,11,7,2] [] Required := by
  refine priced 12 [(1,p 0x6cc4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step88955 : Forces 14 118 13 [1,3,0,0,5,10,12,6,0,8,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step88956 : Forces 14 118 13 [1,3,0,0,5,10,0,6,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50405 : Forces 14 118 12 [1,3,0,0,5,10,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step88952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88953⟩, step88954⟩, True.intro⟩, True.intro⟩, step88955⟩, True.intro⟩, step88956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27314 : Forces 14 118 11 [1,3,0,0,5,10,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step50400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50401⟩, step50402⟩, True.intro⟩, True.intro⟩, step50403⟩, True.intro⟩, step50404⟩, True.intro⟩, step50405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50406 : Forces 14 118 12 [1,3,0,0,5,0,10,6,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step88957 : Forces 14 118 13 [1,3,11,0,5,0,10,6,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step88958 : Forces 14 118 13 [1,3,11,12,5,0,10,6,0,8,0,7,2] [] Required := by
  refine priced 10000 [(377,p 0x366ad46cc4a0524e4c83144188),(755,p 0x366ad454a4a0524e4483143188),(189,p 0x1b356a2a5250252722398a)] ?_
  decide +kernel

theorem step133950 : Forces 14 118 14 [1,3,11,0,5,12,10,6,0,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133951 : Forces 14 118 14 [1,3,11,13,5,12,10,6,0,8,0,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step133952 : Forces 14 118 14 [1,3,11,0,5,12,10,6,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step133953 : Forces 14 118 14 [1,3,11,0,5,12,10,6,0,8,13,7,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step88959 : Forces 14 118 13 [1,3,11,0,5,12,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step133950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133952⟩, True.intro⟩, step133953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88960 : Forces 14 118 13 [1,3,11,0,5,0,10,6,12,8,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x1b356a1ab48d5a05ace54a31488c41862083102),(3,p 0xd9ab50d5a45ad04c931468a41852082902),(1,p 0x6cd5a85ad244831468a41852082902)] ?_
  decide +kernel

theorem step133954 : Forces 14 118 14 [1,3,11,0,5,0,10,6,0,8,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step133955 : Forces 14 118 14 [1,3,11,13,5,0,10,6,0,8,12,7,2] [] Required := by
  refine collision 2 5 9 13 29 ?_
  decide +kernel

theorem step133956 : Forces 14 118 14 [1,3,11,0,5,13,10,6,0,8,12,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step133957 : Forces 14 118 14 [1,3,11,0,5,0,10,6,13,8,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step88961 : Forces 14 118 13 [1,3,11,0,5,0,10,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step133954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133955⟩, True.intro⟩, step133956⟩, True.intro⟩, True.intro⟩, step133957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50407 : Forces 14 118 12 [1,3,11,0,5,0,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step88957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88958⟩, True.intro⟩, step88959⟩, True.intro⟩, True.intro⟩, step88960⟩, True.intro⟩, step88961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50408 : Forces 14 118 12 [1,3,0,11,5,0,10,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50409 : Forces 14 118 12 [1,3,0,0,5,11,10,6,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step50410 : Forces 14 118 12 [1,3,0,0,5,0,10,6,11,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(351,p 0x1b356a1ab48b5a0990628d2c518828c2),(176,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step88962 : Forces 14 118 13 [1,3,0,0,5,0,10,6,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step88963 : Forces 14 118 13 [1,3,12,0,5,0,10,6,0,8,11,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step88964 : Forces 14 118 13 [1,3,0,12,5,0,10,6,0,8,11,7,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88965 : Forces 14 118 13 [1,3,0,0,5,12,10,6,0,8,11,7,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step88966 : Forces 14 118 13 [1,3,0,0,5,0,10,6,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50411 : Forces 14 118 12 [1,3,0,0,5,0,10,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step88962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88963⟩, step88964⟩, True.intro⟩, step88965⟩, True.intro⟩, True.intro⟩, step88966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27315 : Forces 14 118 11 [1,3,0,0,5,0,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step50406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50407⟩, step50408⟩, True.intro⟩, step50409⟩, True.intro⟩, True.intro⟩, step50410⟩, True.intro⟩, step50411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27316 : Forces 14 118 11 [1,3,0,0,5,0,0,6,10,8,0,7,2] [] Required := by
  refine priced 9999 [(253,p 0x6cd5a86ad235682ea94629134618830c2),(63,p 0x6cd5a86ad235682aa92628f34518828c2),(127,p 0x6cd5a86ad235682a990628f34518828c2),(190,p 0x6cd5a86ad22d682a990628f34518828c2),(253,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step50412 : Forces 14 118 12 [1,3,0,0,5,0,0,6,0,8,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step50413 : Forces 14 118 12 [1,3,11,0,5,0,0,6,0,8,10,7,2] [] Required := by
  refine priced 10000 [(909,p 0xb94941344831468a41852082902),(1364,p 0xa9294113463142108),(454,p 0x1294913463142108)] ?_
  decide +kernel

theorem step50414 : Forces 14 118 12 [1,3,0,11,5,0,0,6,0,8,10,7,2] [] Required := by
  refine priced 10003 [(625,p 0xd9894154c8314418834518828c2),(312,p 0xb94941344831439882c518828c2),(105,p 0xb94941344731431882c518828c2)] ?_
  decide +kernel

theorem step88967 : Forces 14 118 13 [1,3,0,0,5,11,0,6,0,8,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step88968 : Forces 14 118 13 [1,3,12,0,5,11,0,6,0,8,10,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step88969 : Forces 14 118 13 [1,3,0,12,5,11,0,6,0,8,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88970 : Forces 14 118 13 [1,3,0,0,5,11,12,6,0,8,10,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step88971 : Forces 14 118 13 [1,3,0,0,5,11,0,6,12,8,10,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step50415 : Forces 14 118 12 [1,3,0,0,5,11,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step88967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88968⟩, step88969⟩, True.intro⟩, True.intro⟩, step88970⟩, True.intro⟩, step88971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50416 : Forces 14 118 12 [1,3,0,0,5,0,11,6,0,8,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step50417 : Forces 14 118 12 [1,3,0,0,5,0,0,6,11,8,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27317 : Forces 14 118 11 [1,3,0,0,5,0,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step50412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50413⟩, step50414⟩, True.intro⟩, step50415⟩, step50416⟩, True.intro⟩, step50417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14293 : Forces 14 118 10 [1,3,0,0,5,0,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step27311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27312⟩, step27313⟩, True.intro⟩, step27314⟩, step27315⟩, True.intro⟩, step27316⟩, True.intro⟩, step27317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6820 : Forces 14 118 9 [1,3,0,0,5,0,0,6,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14293
  decide +kernel

theorem step27318 : Forces 14 118 11 [1,3,0,0,5,0,0,6,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step27319 : Forces 14 118 11 [1,3,10,0,5,0,0,6,0,0,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step27320 : Forces 14 118 11 [1,3,0,10,5,0,0,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27321 : Forces 14 118 11 [1,3,0,0,5,10,0,6,0,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step50418 : Forces 14 118 12 [1,3,0,0,5,0,10,6,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50419 : Forces 14 118 12 [1,3,11,0,5,0,10,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step50420 : Forces 14 118 12 [1,3,0,11,5,0,10,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50421 : Forces 14 118 12 [1,3,0,0,5,11,10,6,0,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step50422 : Forces 14 118 12 [1,3,0,0,5,0,10,6,11,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step88972 : Forces 14 118 13 [1,3,0,0,5,0,10,6,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step88973 : Forces 14 118 13 [1,3,12,0,5,0,10,6,0,11,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step88974 : Forces 14 118 13 [1,3,0,12,5,0,10,6,0,11,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step88975 : Forces 14 118 13 [1,3,0,0,5,12,10,6,0,11,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step88976 : Forces 14 118 13 [1,3,0,0,5,0,10,6,12,11,8,7,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step50423 : Forces 14 118 12 [1,3,0,0,5,0,10,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step88972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88973⟩, step88974⟩, True.intro⟩, step88975⟩, True.intro⟩, True.intro⟩, step88976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27322 : Forces 14 118 11 [1,3,0,0,5,0,10,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step50418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50419⟩, step50420⟩, True.intro⟩, step50421⟩, True.intro⟩, True.intro⟩, step50422⟩, step50423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50424 : Forces 14 118 12 [1,3,0,0,5,0,0,6,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step50425 : Forces 14 118 12 [1,3,11,0,5,0,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step50426 : Forces 14 118 12 [1,3,0,11,5,0,0,6,10,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step50427 : Forces 14 118 12 [1,3,0,0,5,11,0,6,10,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step50428 : Forces 14 118 12 [1,3,0,0,5,0,11,6,10,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step50429 : Forces 14 118 12 [1,3,0,0,5,0,0,6,10,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step27323 : Forces 14 118 11 [1,3,0,0,5,0,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step50424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50425⟩, step50426⟩, True.intro⟩, step50427⟩, step50428⟩, True.intro⟩, True.intro⟩, step50429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50430 : Forces 14 118 12 [1,3,0,0,5,0,0,6,0,10,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step50431 : Forces 14 118 12 [1,3,11,0,5,0,0,6,0,10,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step50432 : Forces 14 118 12 [1,3,0,11,5,0,0,6,0,10,8,7,2] [] Required := by
  refine priced 9999 [(270,p 0xd9a94154c8314418834518828c2),(811,p 0xc96941344831439882c518828c2),(541,p 0x1e318c)] ?_
  decide +kernel

theorem step88977 : Forces 14 118 13 [1,3,0,0,5,11,0,6,0,10,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step88978 : Forces 14 118 13 [1,3,12,0,5,11,0,6,0,10,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step88979 : Forces 14 118 13 [1,3,0,12,5,11,0,6,0,10,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step88980 : Forces 14 118 13 [1,3,0,0,5,11,12,6,0,10,8,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step88981 : Forces 14 118 13 [1,3,0,0,5,11,0,6,12,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step50433 : Forces 14 118 12 [1,3,0,0,5,11,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step88977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88978⟩, step88979⟩, True.intro⟩, True.intro⟩, step88980⟩, True.intro⟩, step88981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50434 : Forces 14 118 12 [1,3,0,0,5,0,11,6,0,10,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step50435 : Forces 14 118 12 [1,3,0,0,5,0,0,6,11,10,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step27324 : Forces 14 118 11 [1,3,0,0,5,0,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step50430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50431⟩, step50432⟩, True.intro⟩, step50433⟩, step50434⟩, True.intro⟩, step50435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14294 : Forces 14 118 10 [1,3,0,0,5,0,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step27318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27319⟩, step27320⟩, True.intro⟩, step27321⟩, step27322⟩, True.intro⟩, step27323⟩, step27324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6821 : Forces 14 118 9 [1,3,0,0,5,0,0,6,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step14294
  decide +kernel

theorem step3039 : Forces 14 118 8 [1,3,0,0,5,0,0,0,6,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa990628f34518828c2),(2,p 0x6db6ca524aa688e628d24418820c2),(2,p 0x1b6ca5289a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3040 : Forces 14 118 8 [1,3,7,0,5,0,0,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(385,p 0x36db66a925d54c931478c41862083102),(240,p 0x36db66a925d54c831468c41852082902),(288,p 0x36db65a9255344731468a41852082902),(1106,p 0x1b5ca52889e318c),(529,p 0x1b2d6b2239ce)] ?_
  decide +kernel

theorem step3041 : Forces 14 118 8 [1,3,0,7,5,0,0,0,6,0,0,0,2] [] Required := by
  refine priced 101 [(1,p 0x36db66a925d54c9314418834618830c2),(7,p 0x36db66a925d54c8314398834518828c2),(1,p 0x36db66a925d34c8314398834518828c2),(1,p 0x36dae52924d344731431882c518828c2),(1,p 0x6cb5ac89e318c),(3,p 0x1b2d6b2239ce),(1,p 0x6cb5ac4210)] ?_
  decide +kernel

theorem step3042 : Forces 14 118 8 [1,3,0,0,5,7,0,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(192,p 0x36db66a926d728e612728f34618830c2),(193,p 0x36db66a925d524e612728f34618830c2),(192,p 0x36db66a925d324e612728f34618830c2),(192,p 0x36db66a925d324e612728f34518828c2),(385,p 0x36dae52924d11ce60e72891c318818c2),(192,p 0x325ad6)] ?_
  decide +kernel

end Pure14L118
