import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34963 : Forces 13 101 9 [1,0,0,3,0,4,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step210760 : Forces 13 101 12 [1,8,0,3,0,4,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210761 : Forces 13 101 12 [1,8,11,3,0,4,6,0,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6594c941c4a0c3c72902946),(1,p 0x32aa6420e21061a3148),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step210762 : Forces 13 101 12 [1,8,0,3,11,4,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(145,p 0x19655250712830841442083c618830c2),(290,p 0x19655250712830841442082c418820c2),(869,p 0x6594c941c420c24418820c2),(435,p 0xcaa990838841820c6)] ?_
  decide +kernel

theorem step303340 : Forces 13 101 13 [1,8,0,3,0,4,6,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303341 : Forces 13 101 13 [1,8,12,3,0,4,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step303342 : Forces 13 101 13 [1,8,0,3,12,4,6,11,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e24418820c2)] ?_
  decide +kernel

theorem step303343 : Forces 13 101 13 [1,8,0,3,0,4,6,11,12,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step303344 : Forces 13 101 13 [1,8,0,3,0,4,6,11,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step210763 : Forces 13 101 12 [1,8,0,3,0,4,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step303340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303341⟩, True.intro⟩, step303342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303343⟩, step303344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210764 : Forces 13 101 12 [1,8,0,3,0,4,6,0,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step303345 : Forces 13 101 13 [1,8,0,3,0,4,6,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step303346 : Forces 13 101 13 [1,8,12,3,0,4,6,0,0,11,5,2] [] Required := by
  refine priced 10000 [(1333,p 0xca64a0e21061e3148),(667,p 0xaa6420e21061e3148)] ?_
  decide +kernel

theorem step303347 : Forces 13 101 13 [1,8,0,3,12,4,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step303348 : Forces 13 101 13 [1,8,0,3,0,4,6,12,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step303349 : Forces 13 101 13 [1,8,0,3,0,4,6,0,12,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step210765 : Forces 13 101 12 [1,8,0,3,0,4,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step303345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303346⟩, True.intro⟩, step303347⟩, True.intro⟩, True.intro⟩, step303348⟩, step303349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134496 : Forces 13 101 11 [1,8,0,3,0,4,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step210760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210761⟩, True.intro⟩, step210762⟩, True.intro⟩, True.intro⟩, step210763⟩, step210764⟩, step210765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74625 : Forces 13 101 10 [1,8,0,3,0,4,6,0,0,0,5,2] [] Required := by
  refine advance 5 7 ?_ step134496
  decide +kernel

theorem step34964 : Forces 13 101 9 [1,8,0,3,0,4,6,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74625
  decide +kernel

theorem step34965 : Forces 13 101 9 [1,0,8,3,0,4,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x32caa4a0e25061e394818a3122082),(1,p 0x529421080a1082)] ?_
  decide +kernel

theorem step34966 : Forces 13 101 9 [1,0,0,3,8,4,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(86,p 0x32cb2620e31061882894108a24082),(29,p 0x32cb2620e31061282894108a24082),(86,p 0x19659310718830941479e3882),(891,p 0xcb299283884184922082),(431,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step74626 : Forces 13 101 10 [1,0,0,3,0,4,6,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step74627 : Forces 13 101 10 [1,9,0,3,0,4,6,8,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step74628 : Forces 13 101 10 [1,0,9,3,0,4,6,8,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x1964a4a04a4e25261e394818a3122082),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step74629 : Forces 13 101 10 [1,0,0,3,9,4,6,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step74630 : Forces 13 101 10 [1,0,0,3,0,4,6,8,9,0,5,2] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step74631 : Forces 13 101 10 [1,0,0,3,0,4,6,8,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step34967 : Forces 13 101 9 [1,0,0,3,0,4,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step74626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74627⟩, step74628⟩, True.intro⟩, step74629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74630⟩, step74631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34968 : Forces 13 101 9 [1,0,0,3,0,4,6,0,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629254941c4a0c4472905922082),(1,p 0x32629254941c4a0c3c72904922082),(1,p 0x3262924c941c420c3c72904922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step74632 : Forces 13 101 10 [1,0,0,3,0,4,6,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step74633 : Forces 13 101 10 [1,9,0,3,0,4,6,0,0,8,5,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step74634 : Forces 13 101 10 [1,0,9,3,0,4,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0xcaa4a0e25061e394818a3122082),(417,p 0xca6420e21061e394818a3122082),(1250,p 0x4d121070a1082)] ?_
  decide +kernel

theorem step74635 : Forces 13 101 10 [1,0,0,3,9,4,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step74636 : Forces 13 101 10 [1,0,0,3,0,4,6,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step74637 : Forces 13 101 10 [1,0,0,3,0,4,6,0,9,8,5,2] [] Required := by
  refine priced 10002 [(385,p 0x5c941c4a0c4472905922082),(192,p 0x4c941c420c3c72904922082),(961,p 0x4c941c420c3c62904922082),(193,p 0x4c841c420c3c629048a1082)] ?_
  decide +kernel

theorem step34969 : Forces 13 101 9 [1,0,0,3,0,4,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step74632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74633⟩, step74634⟩, True.intro⟩, step74635⟩, True.intro⟩, True.intro⟩, step74636⟩, step74637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15576 : Forces 13 101 8 [1,0,0,3,0,4,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step34963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34964⟩, step34965⟩, True.intro⟩, step34966⟩, True.intro⟩, True.intro⟩, step34967⟩, step34968⟩, step34969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7160 : Forces 13 101 7 [1,0,0,3,0,4,6,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15576
  decide +kernel

theorem step34970 : Forces 13 101 9 [1,0,0,3,0,4,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step134497 : Forces 13 101 11 [1,8,0,3,0,4,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134498 : Forces 13 101 11 [1,8,10,3,0,4,0,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step134499 : Forces 13 101 11 [1,8,0,3,10,4,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(417,p 0x1725291e39cc)] ?_
  decide +kernel

theorem step210766 : Forces 13 101 12 [1,8,0,3,0,4,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210767 : Forces 13 101 12 [1,8,11,3,0,4,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step210768 : Forces 13 101 12 [1,8,0,3,11,4,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step303350 : Forces 13 101 13 [1,8,0,3,0,4,10,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303351 : Forces 13 101 13 [1,8,12,3,0,4,10,6,11,0,5,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step303352 : Forces 13 101 13 [1,8,0,3,12,4,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step303353 : Forces 13 101 13 [1,8,0,3,0,4,10,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step210769 : Forces 13 101 12 [1,8,0,3,0,4,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step303350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303351⟩, True.intro⟩, step303352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210770 : Forces 13 101 12 [1,8,0,3,0,4,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step134500 : Forces 13 101 11 [1,8,0,3,0,4,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step210766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210767⟩, True.intro⟩, step210768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210769⟩, step210770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210771 : Forces 13 101 12 [1,8,0,3,0,4,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303354 : Forces 13 101 13 [1,8,11,3,0,4,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step303355 : Forces 13 101 13 [1,8,11,3,12,4,0,6,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step303356 : Forces 13 101 13 [1,8,11,3,0,4,12,6,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step303357 : Forces 13 101 13 [1,8,11,3,0,4,0,6,10,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step210772 : Forces 13 101 12 [1,8,11,3,0,4,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step303354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303355⟩, True.intro⟩, step303356⟩, True.intro⟩, True.intro⟩, step303357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210773 : Forces 13 101 12 [1,8,0,3,11,4,0,6,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520992730839441c834618830c2)] ?_
  decide +kernel

theorem step303358 : Forces 13 101 13 [1,8,0,3,0,4,11,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303359 : Forces 13 101 13 [1,8,12,3,0,4,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step303360 : Forces 13 101 13 [1,8,0,3,12,4,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step303361 : Forces 13 101 13 [1,8,0,3,0,4,11,6,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step210774 : Forces 13 101 12 [1,8,0,3,0,4,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step303358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303359⟩, True.intro⟩, step303360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210775 : Forces 13 101 12 [1,8,0,3,0,4,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step134501 : Forces 13 101 11 [1,8,0,3,0,4,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step210771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210772⟩, True.intro⟩, step210773⟩, True.intro⟩, step210774⟩, True.intro⟩, True.intro⟩, step210775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210776 : Forces 13 101 12 [1,8,0,3,0,4,0,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210777 : Forces 13 101 12 [1,8,11,3,0,4,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3462902946),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step210778 : Forces 13 101 12 [1,8,0,3,11,4,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step210779 : Forces 13 101 12 [1,8,0,3,0,4,11,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step210780 : Forces 13 101 12 [1,8,0,3,0,4,0,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step134502 : Forces 13 101 11 [1,8,0,3,0,4,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step210776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210777⟩, True.intro⟩, step210778⟩, True.intro⟩, step210779⟩, True.intro⟩, step210780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74638 : Forces 13 101 10 [1,8,0,3,0,4,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step134497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134498⟩, True.intro⟩, step134499⟩, True.intro⟩, step134500⟩, True.intro⟩, step134501⟩, step134502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34971 : Forces 13 101 9 [1,8,0,3,0,4,0,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74638
  decide +kernel

theorem step34972 : Forces 13 101 9 [1,0,8,3,0,4,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x32c96941324e61e394818a3122082),(834,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step34973 : Forces 13 101 9 [1,0,0,3,8,4,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c96941120e61072883906962882)] ?_
  decide +kernel

theorem step74639 : Forces 13 101 10 [1,0,0,3,0,4,8,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step210781 : Forces 13 101 12 [1,9,0,3,0,4,8,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210782 : Forces 13 101 12 [1,9,11,3,0,4,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step210783 : Forces 13 101 12 [1,9,0,3,11,4,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step210784 : Forces 13 101 12 [1,9,0,3,0,4,8,6,11,0,5,2] [] Required := by
  refine priced 10001 [(400,p 0xc98a48c520628e31462649483c618830c2),(267,p 0x32629229481a314824418820c2),(533,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step210785 : Forces 13 101 12 [1,9,0,3,0,4,8,6,0,11,5,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step134503 : Forces 13 101 11 [1,9,0,3,0,4,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step210781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210782⟩, True.intro⟩, step210783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210784⟩, step210785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74640 : Forces 13 101 10 [1,9,0,3,0,4,8,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step134503
  decide +kernel

theorem step74641 : Forces 13 101 10 [1,0,9,3,0,4,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74642 : Forces 13 101 10 [1,0,0,3,9,4,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step74643 : Forces 13 101 10 [1,0,0,3,0,4,8,6,9,0,5,2] [] Required := by
  refine priced 4998 [(112,p 0x19314918a40c51c628c4c929089e3882),(16,p 0x19314918a40c51c628c4c92906922082),(513,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step74644 : Forces 13 101 10 [1,0,0,3,0,4,8,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step34974 : Forces 13 101 9 [1,0,0,3,0,4,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step74639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74640⟩, step74641⟩, True.intro⟩, step74642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74643⟩, step74644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74645 : Forces 13 101 10 [1,0,0,3,0,4,0,6,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step210786 : Forces 13 101 12 [1,9,0,3,0,4,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210787 : Forces 13 101 12 [1,9,11,3,0,4,0,6,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step210788 : Forces 13 101 12 [1,9,0,3,11,4,0,6,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step210789 : Forces 13 101 12 [1,9,0,3,0,4,11,6,8,0,5,2] [] Required := by
  refine priced 10002 [(278,p 0xc98a48c520628e314626494844618830c2),(833,p 0x32629229481e31482c418820c2)] ?_
  decide +kernel

theorem step210790 : Forces 13 101 12 [1,9,0,3,0,4,0,6,8,11,5,2] [] Required := by
  refine priced 49 [(1,p 0x1524e622414834618830c2),(2,p 0x1324e61e394834418820c2),(1,p 0x1324e61e39482c418820c2),(2,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step134504 : Forces 13 101 11 [1,9,0,3,0,4,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step210786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210787⟩, True.intro⟩, step210788⟩, True.intro⟩, step210789⟩, True.intro⟩, True.intro⟩, step210790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74646 : Forces 13 101 10 [1,9,0,3,0,4,0,6,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step134504
  decide +kernel

theorem step74647 : Forces 13 101 10 [1,0,9,3,0,4,0,6,8,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step74648 : Forces 13 101 10 [1,0,0,3,9,4,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step74649 : Forces 13 101 10 [1,0,0,3,0,4,9,6,8,0,5,2] [] Required := by
  refine priced 4998 [(112,p 0x19314918a40c51c628c4c929089e3882),(16,p 0x19314918a40c51c628c4c92906922082),(513,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step74650 : Forces 13 101 10 [1,0,0,3,0,4,0,6,8,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step34975 : Forces 13 101 9 [1,0,0,3,0,4,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step74645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74646⟩, step74647⟩, True.intro⟩, step74648⟩, True.intro⟩, step74649⟩, True.intro⟩, True.intro⟩, step74650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74651 : Forces 13 101 10 [1,0,0,3,0,4,0,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step210791 : Forces 13 101 12 [1,9,0,3,0,4,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210792 : Forces 13 101 12 [1,9,11,3,0,4,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3462902946),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step210793 : Forces 13 101 12 [1,9,0,3,11,4,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step210794 : Forces 13 101 12 [1,9,0,3,0,4,11,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step210795 : Forces 13 101 12 [1,9,0,3,0,4,0,6,11,8,5,2] [] Required := by
  refine priced 49 [(1,p 0x1524e622414834618830c2),(2,p 0x1324e61e394834418820c2),(1,p 0x1324e61e39482c418820c2),(2,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step134505 : Forces 13 101 11 [1,9,0,3,0,4,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step210791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210792⟩, True.intro⟩, step210793⟩, True.intro⟩, step210794⟩, True.intro⟩, step210795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74652 : Forces 13 101 10 [1,9,0,3,0,4,0,6,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step134505
  decide +kernel

theorem step74653 : Forces 13 101 10 [1,0,9,3,0,4,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0xc98941324e622394818a3122082),(238,p 0xc98941324e61e394818a3122082),(953,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step74654 : Forces 13 101 10 [1,0,0,3,9,4,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step74655 : Forces 13 101 10 [1,0,0,3,0,4,9,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step74656 : Forces 13 101 10 [1,0,0,3,0,4,0,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step34976 : Forces 13 101 9 [1,0,0,3,0,4,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step74651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74652⟩, step74653⟩, True.intro⟩, step74654⟩, True.intro⟩, step74655⟩, True.intro⟩, step74656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15577 : Forces 13 101 8 [1,0,0,3,0,4,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step34970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34971⟩, step34972⟩, True.intro⟩, step34973⟩, True.intro⟩, step34974⟩, True.intro⟩, step34975⟩, step34976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7161 : Forces 13 101 7 [1,0,0,3,0,4,0,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15577
  decide +kernel

theorem step34977 : Forces 13 101 9 [1,0,0,3,0,4,0,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step134506 : Forces 13 101 11 [1,8,0,3,0,4,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134507 : Forces 13 101 11 [1,8,10,3,0,4,0,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step210796 : Forces 13 101 12 [1,8,0,3,10,4,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step210797 : Forces 13 101 12 [1,8,11,3,10,4,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step210798 : Forces 13 101 12 [1,8,0,3,10,4,11,0,6,0,5,2] [] Required := by
  refine priced 9998 [(145,p 0xc98a4992d071483094144a083c618830c2),(1014,p 0x32629254941c4a0c34418820c2),(290,p 0x64a5244a10)] ?_
  decide +kernel

theorem step210799 : Forces 13 101 12 [1,8,0,3,10,4,0,11,6,0,5,2] [] Required := by
  refine collision 3 6 7 9 17 ?_
  decide +kernel

theorem step210800 : Forces 13 101 12 [1,8,0,3,10,4,0,0,6,11,5,2] [] Required := by
  refine collision 3 6 8 10 17 ?_
  decide +kernel

theorem step134508 : Forces 13 101 11 [1,8,0,3,10,4,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step210796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210798⟩, step210799⟩, True.intro⟩, step210800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134509 : Forces 13 101 11 [1,8,0,3,0,4,10,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step210801 : Forces 13 101 12 [1,8,0,3,0,4,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210802 : Forces 13 101 12 [1,8,11,3,0,4,0,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229482649cc3c62903146)] ?_
  decide +kernel

theorem step210803 : Forces 13 101 12 [1,8,0,3,11,4,0,10,6,0,5,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520c96730939449c834618830c2),(1,p 0xc98a48c520992730839439c834518828c2),(2,p 0xc98a48c520992730739439c834518828c2),(1,p 0xc98a48c520992730739439c834418820c2)] ?_
  decide +kernel

theorem step210804 : Forces 13 101 12 [1,8,0,3,0,4,11,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step210805 : Forces 13 101 12 [1,8,0,3,0,4,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step134510 : Forces 13 101 11 [1,8,0,3,0,4,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step210801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210802⟩, True.intro⟩, step210803⟩, True.intro⟩, step210804⟩, True.intro⟩, True.intro⟩, step210805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134511 : Forces 13 101 11 [1,8,0,3,0,4,0,0,6,10,5,2] [] Required := by
  refine priced 9999 [(667,p 0x65324e61e394834418820c2),(666,p 0x55320e61e39482c418820c2)] ?_
  decide +kernel

theorem step74657 : Forces 13 101 10 [1,8,0,3,0,4,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step134506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134507⟩, True.intro⟩, step134508⟩, True.intro⟩, step134509⟩, step134510⟩, True.intro⟩, step134511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34978 : Forces 13 101 9 [1,8,0,3,0,4,0,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74657
  decide +kernel

theorem step34979 : Forces 13 101 9 [1,0,8,3,0,4,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(577,p 0x32629255324e61e314818a3122082),(192,p 0x32629255320e61e314818a3122082),(193,p 0x3262924d320e61e314818a3122082),(384,p 0x3262924d320e61e314814a3122082),(192,p 0x3262924d320e61a314814a3122082),(193,p 0x4cf1ce60e1882)] ?_
  decide +kernel

theorem step34980 : Forces 13 101 9 [1,0,0,3,8,4,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(485,p 0x32629265728e612728939079a3082),(196,p 0x32629265320e60e728739069a3082),(159,p 0x3262925511ce60e72873906922082),(37,p 0xc98a4913c739848a1082),(1082,p 0x294a0a1082)] ?_
  decide +kernel

theorem step34981 : Forces 13 101 9 [1,0,0,3,0,4,8,0,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629254941c4a0c3c72906922082),(1,p 0x32629254941c4a0c3c72904922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step34982 : Forces 13 101 9 [1,0,0,3,0,4,0,8,6,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x32629231482649cc3c72906962882),(312,p 0x32629231482649cc3c72906922082),(625,p 0x32629229482649cc3c72905922082)] ?_
  decide +kernel

theorem step34983 : Forces 13 101 9 [1,0,0,3,0,4,0,0,6,8,5,2] [] Required := by
  refine priced 10002 [(952,p 0xba649cc3c72905922082),(477,p 0xaa239cc3c62904922082),(238,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step15578 : Forces 13 101 8 [1,0,0,3,0,4,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34978⟩, step34979⟩, True.intro⟩, step34980⟩, True.intro⟩, step34981⟩, step34982⟩, True.intro⟩, step34983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7162 : Forces 13 101 7 [1,0,0,3,0,4,0,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15578
  decide +kernel

end Pure13L101
